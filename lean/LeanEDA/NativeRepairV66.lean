import LeanEDA.NativePhysicalV66
import LeanEDA.NativeTimingV66
import LeanEDA.NativeOptimizeV65

/-! Deterministic, all-corner physical repair. Every candidate changes the
actual cell graph; timing caches evaluate the new loads and forward cones.
Final admission binds the physical graph to the original certified mapping.
No external synthesis, optimizer, or timing process is used here. -/
namespace LeanEDA.NativeRepairV66
open Backend NativeLibertyV65 NativeMappingV65 NativeTimingV65
open NativePhysicalV66
abbrev Metrics := NativeOptimizeV65.Metrics
abbrev Cache := NativeTimingV66.Cache

structure Options where
  enabled : Bool := true
  objective : String := "area"
  buffers : Bool := true
  sizing : Bool := true
  cloning : Bool := true
  fullTiming : Bool := false
  fanoutLimit : Nat := 12
  treeBranch : Nat := 8
  targetLoadPf : Float := 0.030
  targetBufferSlewNs : Float := 0.40
  cloneThreshold : Nat := 96
  cloneCopies : Nat := 4
  batch74 : Bool := false
  sizingRounds : Nat := 6
  sizingTargets : Nat := 40
  sizingTrials : Nat := 2
  holdPasses : Nat := 6
  workLimit : Nat := 20000000
  deriving Inhabited, Repr

structure Changes where
  buffers : Nat := 0
  clones : Nat := 0
  resizedComb : Nat := 0
  resizedFlops : Nat := 0
  holdBuffers : Nat := 0
  deriving Inhabited, Repr

structure Work where
  fullCornerAnalyses : Nat := 0
  incrementalCornerUpdates : Nat := 0
  evaluatedComb : Nat := 0
  reusedComb : Nat := 0
  evaluatedFlops : Nat := 0
  reusedFlops : Nat := 0
  evaluatedEndpoints : Nat := 0
  reusedEndpoints : Nat := 0
  changedLoads : Nat := 0
  changedSignals : Nat := 0
  trials : Nat := 0
  acceptedTrials : Nat := 0
  rejectedTrials : Nat := 0
  deriving Inhabited, Repr

def Work.add (w : Work) (s : NativeTimingV66.Statistics) : Work :=
  {w with
    fullCornerAnalyses := w.fullCornerAnalyses + if s.fullInitialization then 1 else 0
    incrementalCornerUpdates := w.incrementalCornerUpdates + if s.fullInitialization then 0 else 1
    evaluatedComb := w.evaluatedComb+s.evaluatedComb, reusedComb := w.reusedComb+s.reusedComb
    evaluatedFlops := w.evaluatedFlops+s.evaluatedFlops, reusedFlops := w.reusedFlops+s.reusedFlops
    evaluatedEndpoints := w.evaluatedEndpoints+s.evaluatedEndpoints
    reusedEndpoints := w.reusedEndpoints+s.reusedEndpoints
    changedLoads := w.changedLoads+s.changedLoads, changedSignals := w.changedSignals+s.changedSignals}

def Work.merge (a b : Work) : Work := {
  fullCornerAnalyses := a.fullCornerAnalyses+b.fullCornerAnalyses
  incrementalCornerUpdates := a.incrementalCornerUpdates+b.incrementalCornerUpdates
  evaluatedComb := a.evaluatedComb+b.evaluatedComb,reusedComb := a.reusedComb+b.reusedComb
  evaluatedFlops := a.evaluatedFlops+b.evaluatedFlops,reusedFlops := a.reusedFlops+b.reusedFlops
  evaluatedEndpoints := a.evaluatedEndpoints+b.evaluatedEndpoints,reusedEndpoints := a.reusedEndpoints+b.reusedEndpoints
  changedLoads := a.changedLoads+b.changedLoads,changedSignals := a.changedSignals+b.changedSignals
  trials := a.trials+b.trials,acceptedTrials := a.acceptedTrials+b.acceptedTrials
  rejectedTrials := a.rejectedTrials+b.rejectedTrials }

def Work.toJson (w : Work) : Lean.Json := Lean.Json.mkObj [
  ("full_corner_analyses",Lean.toJson w.fullCornerAnalyses),
  ("incremental_corner_updates",Lean.toJson w.incrementalCornerUpdates),
  ("evaluated_combinational_cells",Lean.toJson w.evaluatedComb),
  ("reused_combinational_cells",Lean.toJson w.reusedComb),
  ("evaluated_flops",Lean.toJson w.evaluatedFlops),("reused_flops",Lean.toJson w.reusedFlops),
  ("evaluated_endpoints",Lean.toJson w.evaluatedEndpoints),("reused_endpoints",Lean.toJson w.reusedEndpoints),
  ("changed_loads",Lean.toJson w.changedLoads),("changed_signals",Lean.toJson w.changedSignals),
  ("trials",Lean.toJson w.trials),("accepted_trials",Lean.toJson w.acceptedTrials),
  ("rejected_trials",Lean.toJson w.rejectedTrials)]

def Changes.toJson (c : Changes) : Lean.Json := Lean.Json.mkObj [
  ("inserted_buffers",Lean.toJson c.buffers),("combinational_clones",Lean.toJson c.clones),
  ("resized_combinational_cells",Lean.toJson c.resizedComb),
  ("resized_flops",Lean.toJson c.resizedFlops),("hold_buffers",Lean.toJson c.holdBuffers)]

def area (lib : Library) (d : Design) : Float :=
  d.mapped.comb.foldl (fun a inst => a+lib.cells[inst.cell]!.area) 0.0 +
  d.mapped.flops.foldl (fun a inst => a+lib.seqCells[inst.cell]!.area) 0.0

def metrics (lib : Library) (d : Design) (caches : Array Cache) : Metrics := Id.run do
  let mut setup := (caches[0]?.map (·.report.worstSetupSlackNs)).getD 0.0
  let mut hold : Option Float := none
  let mut electrical := 0
  let mut feasible := !caches.isEmpty
  for cache in caches do
    let r := cache.report
    setup := min setup r.worstSetupSlackNs
    if let some h := r.worstHoldSlackNs then
      hold := some (min (hold.getD h) h)
      if h < 0 then feasible := false
    electrical := electrical+r.capacitanceViolations+r.slewViolations
    if r.worstSetupSlackNs < 0 || r.capacitanceViolations+r.slewViolations > 0 then feasible := false
  return {
    area := area lib d,cells := d.mapped.comb.size+d.mapped.flops.size
    worstSetupSlackNs := setup,worstHoldSlackNs := hold,electricalViolations := electrical,feasible}

def metricsJson (m : Metrics) : Lean.Json := Lean.Json.mkObj [
  ("area",floatJson m.area),("cells",Lean.toJson m.cells),
  ("worst_setup_slack_ns",floatJson m.worstSetupSlackNs),
  ("worst_hold_slack_ns",m.worstHoldSlackNs.map floatJson |>.getD Lean.Json.null),
  ("electrical_violations",Lean.toJson m.electricalViolations),("all_corner_feasible",Lean.toJson m.feasible)]

private structure State where
  design : Design
  caches : Array Cache
  metrics : Metrics
  work : Work := {}
  changes : Changes := {}
  history : Array Lean.Json := #[]

structure Result where
  library : Library
  design : Design
  certificate : NativePhysicalV66.Certified library design
  caches : Array Cache
  metrics : Metrics
  initial : Metrics
  changes : Changes
  work : Work
  history : Array Lean.Json
  options : Options

def Result.timings (r : Result) : Array Report := r.caches.map (·.report)

def Result.toJson (r : Result) : Lean.Json := Lean.Json.mkObj [
  ("schema",Lean.toJson "leaneda.physical-repair.v66"),
  ("enabled",Lean.toJson r.options.enabled),
  ("objective",Lean.toJson r.options.objective),
  ("buffering_enabled",Lean.toJson r.options.buffers),("sizing_enabled",Lean.toJson r.options.sizing),
  ("cloning_enabled",Lean.toJson r.options.cloning),("incremental_timing",Lean.toJson (!r.options.fullTiming)),
  ("fanout_limit",Lean.toJson r.options.fanoutLimit),("tree_branch",Lean.toJson r.options.treeBranch),
  ("target_load_pf",floatJson r.options.targetLoadPf),
  ("before",metricsJson r.initial),("after",metricsJson r.metrics),
  ("changes",r.changes.toJson),("timing_work_including_rejected_trials",r.work.toJson),
  ("history",Lean.Json.arr r.history),("certificate",r.certificate.toJson),
  ("model",Lean.toJson "all supplied NLDM corners; ideal interconnect and clock; setup, hold, cap and transition checked jointly")]

private def event (phase : String) (s : State) : Lean.Json :=
  (metricsJson s.metrics).mergeObj (Lean.Json.mkObj [
    ("phase",Lean.toJson phase),("changes",s.changes.toJson)])

private structure Context where
  lib : Library
  corners : Array Library
  comb : Array (Array CombCell)
  seq : Array (Array SeqCell)
  buffers : Array Nat
  constraints : Constraints

private def context (libraries : Array Library) (c : Constraints) : Except String Context := do
  let some lib := libraries[0]? | throw "physical repair: no mapping library"
  let mut comb := #[]
  let mut seq := #[]
  for corner in libraries do
    let cb := corner.cells.foldl (fun (m : Std.HashMap String CombCell) x => m.insert x.name x) {}
    let sb := corner.seqCells.foldl (fun (m : Std.HashMap String SeqCell) x => m.insert x.name x) {}
    let mut cs := #[]
    for x in lib.cells do
      let some y := cb[x.name]? | throw s!"physical repair: {x.name} absent at {corner.name}"
      if x.inputs.map (·.name) != y.inputs.map (·.name) || x.truth != y.truth then
        throw "physical repair: incompatible combinational corner"
      cs := cs.push y
    let mut ss := #[]
    for x in lib.seqCells do
      let some y := sb[x.name]? | throw s!"physical repair: {x.name} absent at {corner.name}"
      if x.data != y.data || x.clock != y.clock || x.output != y.output ||
        x.reset.map (fun r => (r.pin,r.activeHigh,r.value)) != y.reset.map (fun r => (r.pin,r.activeHigh,r.value)) then
        throw "physical repair: incompatible sequential corner"
      ss := ss.push y
    comb := comb.push cs
    seq := seq.push ss
  let buffers := (Array.range lib.cells.size).filter fun i =>
    lib.cells[i]!.inputs.size == 1 && lib.cells[i]!.truth == 2
  return {lib,corners := libraries,comb,seq,buffers,constraints := c}

private def update (ctx : Context) (s : State) (d : Design) (options : Options) : Except String State := do
  let d ← topological d
  let mut caches := #[]
  let mut work := s.work
  for i in [:ctx.corners.size] do
    let cache ← if options.fullTiming then
        NativeTimingV66.initialize ctx.lib ctx.corners[i]! d.mapped ctx.constraints
      else NativeTimingV66.update s.caches[i]! d.mapped
    if cache.report.worstSetupSlackNs.isNaN || cache.report.worstSetupSlackNs.isInf ||
        cache.report.worstHoldSlackNs.any (fun h => h.isNaN || h.isInf) then
      throw "physical repair: non-finite timing result"
    caches := caches.push cache
    work := work.add cache.stats
  return {s with
    design := d,caches,metrics := metrics ctx.lib d caches
    work := {work with trials := work.trials+1}}

private def holdSafe (m : Metrics) : Bool := !(m.worstHoldSlackNs.any (· < 0.0))

/-- Feasibility precedes cost. While repairing, never admit a new hold
failure; then reduce electrical violations and worst setup delay. -/
private def improves (objective : String) (a b : Metrics) : Bool :=
  if holdSafe a != holdSafe b then holdSafe a
  else if a.feasible != b.feasible then a.feasible
  else if a.electricalViolations != b.electricalViolations then a.electricalViolations < b.electricalViolations
  else if !holdSafe a && a.worstHoldSlackNs != b.worstHoldSlackNs then
    a.worstHoldSlackNs.getD 0.0 > b.worstHoldSlackNs.getD 0.0
  else if !a.feasible then
    a.worstSetupSlackNs > b.worstSetupSlackNs+0.000001 ||
      (a.worstSetupSlackNs == b.worstSetupSlackNs && a.area < b.area)
  else if objective == "timing" then
    a.worstSetupSlackNs > b.worstSetupSlackNs || (a.worstSetupSlackNs == b.worstSetupSlackNs && a.area < b.area)
  else a.area < b.area || (a.area == b.area && a.worstSetupSlackNs > b.worstSetupSlackNs)

private def negativeSetupSum (s : State) : Float :=
  s.caches.foldl (fun total cache => cache.report.endpoints.foldl
    (fun t endpoint => t+max 0.0 (-endpoint.setupSlackNs)) total) 0.0

private def negativeHoldSum (s : State) : Float :=
  s.caches.foldl (fun total cache => cache.report.endpoints.foldl
    (fun t endpoint => t+max 0.0 (-(endpoint.holdSlackNs.getD 0.0))) total) 0.0

private def protectsSetup (before after : State) (preserveFailing : Bool := false) : Bool := Id.run do
  if before.caches.size != after.caches.size then return false
  for i in [:before.caches.size] do
    let next := after.caches[i]!.report.endpoints.foldl
      (fun (m : Std.HashMap (String × String) Float) e => m.insert (e.kind,e.name) e.setupSlackNs) {}
    for endpoint in before.caches[i]!.report.endpoints do
      let some slack := next[(endpoint.kind,endpoint.name)]? | return false
      if endpoint.setupSlackNs ≥ 0.0 && slack < 0.0 then return false
      if preserveFailing && endpoint.setupSlackNs < 0.0 && slack < endpoint.setupSlackNs-0.000001 then return false
  return true

/-- Equal worst paths are common in replicated data lanes. Improving one
lane must be allowed even while another lane keeps WNS unchanged. -/
private def improvesState (objective : String) (a b : State) : Bool :=
  protectsSetup b a && (improves objective a.metrics b.metrics ||
    (!a.metrics.feasible && holdSafe a.metrics && holdSafe b.metrics &&
      a.metrics.electricalViolations ≤ b.metrics.electricalViolations &&
      a.metrics.worstSetupSlackNs ≥ b.metrics.worstSetupSlackNs-0.000001 &&
      negativeSetupSum a < negativeSetupSum b-0.000001))

private def sinks (d : Design) : Array (Array Sink) := Id.run do
  let mut out := Array.replicate d.mapped.source.nodes.size (#[] : Array Sink)
  for i in [:d.mapped.comb.size] do
    let inst := d.mapped.comb[i]!
    for k in [:inst.inputs.size] do
      let w := inst.inputs[k]!
      out := out.set! w (out[w]!.push (.comb i k))
  for i in [:d.mapped.flops.size] do
    let inst := d.mapped.flops[i]!
    let ff := d.mapped.source.flops[inst.sourceIndex]!
    out := out.set! ff.d (out[ff.d]!.push (.data i))
    if let some w := inst.resetWire then out := out.set! w (out[w]!.push (.reset i))
  for i in [:d.mapped.source.outputs.size] do
    let port := d.mapped.source.outputs[i]!
    for k in [:port.bus.width] do
      let w := port.bus.bits[k]!
      out := out.set! w (out[w]!.push (.output i k))
  return out

private def pinCap (p : Pin) : Float :=
  max (p.riseCapacitance.getD p.capacitance) (p.fallCapacitance.getD p.capacitance)

private def sinkCap (ctx : Context) (d : Design) (sink : Sink) : Float := Id.run do
  let mut cap := 0.0
  for c in [:ctx.corners.size] do
    let next := match sink with
      | .comb i pin => pinCap ctx.comb[c]![d.mapped.comb[i]!.cell]!.inputs[pin]!
      | .data i =>
        let cell := ctx.seq[c]![d.mapped.flops[i]!.cell]!
        (cell.inputs.find? (·.name == cell.data)).map pinCap |>.getD 0.0
      | .reset i =>
        let cell := ctx.seq[c]![d.mapped.flops[i]!.cell]!
        (cell.inputs.find? (fun p => cell.reset.any (·.pin == p.name))).map pinCap |>.getD 0.0
      | .output .. => ctx.constraints.outputLoadPf
    cap := max cap next
  return cap

private def partition (ctx : Context) (d : Design) (ss : Array Sink) (count : Nat) (load : Float) : Array (Array Sink) := Id.run do
  let mut groups := #[]
  let mut group := #[]
  let mut cap := 0.0
  for sink in ss do
    let pc := sinkCap ctx d sink
    if !group.isEmpty && (group.size ≥ count || cap+pc > load) then
      groups := groups.push group
      group := #[]
      cap := 0.0
    group := group.push sink
    cap := cap+pc
  if !group.isEmpty then groups := groups.push group
  return groups

private def bufferCell (ctx : Context) (load : Float) (options : Options) : Except String Nat := do
  let signal : SignalTiming := {
    riseSlew := ctx.constraints.inputSlewNs,fallSlew := ctx.constraints.inputSlewNs
    earlyRiseSlew := ctx.constraints.inputSlewNs,earlyFallSlew := ctx.constraints.inputSlewNs,active := true}
  let mut best : Option (Nat × Bool × Float × Float) := none
  for i in ctx.buffers do
    let mut good := true
    let mut worst := 0.0
    for c in [:ctx.corners.size] do
      let cell := ctx.comb[c]![i]!
      let (s,_,_) ← NativeTimingV66.estimateCell cell ⟨0,i,#[0]⟩ #[signal] (load,load)
      if cell.maxCapacitance.any (· < load*1.05) || max s.riseSlew s.fallSlew > options.targetBufferSlewNs then good := false
      worst := max worst (max s.rise s.fall)
    let cost := ctx.lib.cells[i]!.area
    let take := match best with
      | none => true
      | some (_,ok,delay,area) =>
        if good != ok then good else if good then cost < area || (cost == area && worst < delay) else worst < delay
    if take then best := some (i,good,worst,cost)
  let some (i,_,_,_) := best | throw "physical repair: library has no admitted identity buffer"
  return i

private def bufferGroups (ctx : Context) (d : Design) (wire : Wire) (groups : Array (Array Sink))
    (options : Options) : Except String (Design × Array Sink × Nat) := do
  let mut d := d
  let mut upstream := #[]
  let mut added := 0
  for group in groups do
    let load := group.foldl (fun a sink => a+sinkCap ctx d sink) 0.0
    let cell ← bufferCell ctx load options
    let index := d.mapped.comb.size
    let (next,output) ← appendBuffer ctx.lib d wire cell
    d := next
    for sink in group do d ← reconnect d sink output
    upstream := upstream.push (.comb index 0)
    added := added+1
  return (d,upstream,added)

private def buffered (ctx : Context) (s : State) (options : Options) : Except String (Design × Nat) := do
  let all := sinks s.design
  let mut d := s.design
  let mut added := 0
  let cache := s.caches[0]!
  for wire in [:all.size] do
    let driven := (cache.combIndex[wire]?.getD none).isSome || (cache.flopIndex[wire]?.getD none).isSome
    let ss := all[wire]!
    if driven && ss.size > 1 then
      let cap := ss.foldl (fun a sink => a+sinkCap ctx d sink) 0.0
      if ss.size > options.fanoutLimit || cap > options.targetLoadPf then
        let groups := partition ctx d ss options.fanoutLimit options.targetLoadPf
        let (next,upstream,n) ← bufferGroups ctx d wire groups options
        d := next
        added := added+n
        let mut upstream := upstream
        for _ in [:24] do
          if upstream.size > options.treeBranch then
            let groups := partition ctx d upstream options.treeBranch options.targetLoadPf
            if groups.size < upstream.size then
              let (next,up,n) ← bufferGroups ctx d wire groups options
              d := next
              upstream := up
              added := added+n
  return (d,added)

private def cloned (ctx : Context) (s : State) (options : Options) : Except String (Design × Nat) := do
  let all := sinks s.design
  let mut d := s.design
  let mut added := 0
  for i in [:s.design.mapped.comb.size] do
    let inst := s.design.mapped.comb[i]!
    let ss := all[inst.output]!
    if ss.size ≥ options.cloneThreshold && inst.inputs.size ≤ 3 then
      let copies := min options.cloneCopies (ss.size/options.fanoutLimit)
      if copies > 1 then
        for copy in [1:copies] do
          let (next,output) ← cloneComb ctx.lib d i
          d := next
          added := added+1
          for k in [:ss.size] do
            if k % copies == copy then d ← reconnect d ss[k]! output
  return (d,added)

private def holdRepair (ctx : Context) (s : State) (options : Options) : Except String State := do
  if !options.buffers then return s
  let mut s := s
  let mut stopped := false
  for _ in [:options.holdPasses] do
    if !stopped && !holdSafe s.metrics then
      let mut targets : Std.HashSet Nat := {}
      for cache in s.caches do
        for i in [:s.design.mapped.flops.size] do
          let q := s.design.mapped.source.flops[s.design.mapped.flops[i]!.sourceIndex]!.q
          if (cache.registerRecords[q]!.endpoint.bind (·.holdSlackNs)).any (· < 0.0) then
            targets := targets.insert i
      if !targets.isEmpty then
        let mut d := s.design
        let mut added := 0
        for i in [:s.design.mapped.flops.size] do
          if targets.contains i then
            let inst := d.mapped.flops[i]!
            let ff := d.mapped.source.flops[inst.sourceIndex]!
            let cell ← bufferCell ctx (sinkCap ctx d (.data i)) options
            let (next,output) ← appendBuffer ctx.lib d ff.d cell
            d ← reconnect next (.data i) output
            added := added+1
        let candidate ← update ctx s d options
        if protectsSetup s candidate true &&
            candidate.metrics.electricalViolations ≤ s.metrics.electricalViolations &&
            candidate.metrics.worstHoldSlackNs.getD 0.0 ≥ s.metrics.worstHoldSlackNs.getD 0.0-0.000001 &&
            negativeHoldSum candidate < negativeHoldSum s-0.000001 then
          s := {candidate with
            work := {candidate.work with acceptedTrials := candidate.work.acceptedTrials+1}
            changes := {s.changes with
              buffers := s.changes.buffers+added
              holdBuffers := s.changes.holdBuffers+added}}
        else
          s := {s with work := {candidate.work with rejectedTrials := candidate.work.rejectedTrials+1}}
          stopped := true
  return s

private def localScore (ctx : Context) (s : State) (wire : Wire) (cell : Nat) (isFF : Bool) : Except String Float := do
  let mut score := 0.0
  for c in [:s.caches.size] do
    let cache := s.caches[c]!
    let (signal,_,_) ← if isFF then
        NativeTimingV66.estimateLaunch ctx.seq[c]![cell]! cache.loads[wire]! ctx.constraints
      else do
        let some i := cache.combIndex[wire]?.getD none | throw "physical repair: no driver for sizing"
        NativeTimingV66.estimateCell ctx.comb[c]![cell]! {(s.design.mapped.comb[i]!) with cell := cell}
          cache.signals cache.loads[wire]!
    let cap := max cache.loads[wire]!.1 cache.loads[wire]!.2
    let maxCap := if isFF then ctx.seq[c]![cell]!.maxCapacitance else ctx.comb[c]![cell]!.maxCapacitance
    let maxSlew := (if isFF then ctx.seq[c]![cell]!.maxTransition else ctx.comb[c]![cell]!.maxTransition)
      |>.or ctx.corners[c]!.defaultMaxTransition
    let mut penalty := 0.0
    if let some limit := maxCap then
      if cap > limit then penalty := penalty+1000.0*(cap/limit-1.0)
    if let some limit := maxSlew then
      if max signal.riseSlew signal.fallSlew > limit then
        penalty := penalty+1000.0*(max signal.riseSlew signal.fallSlew/limit-1.0)
    score := max score (max signal.rise signal.fall + 0.1*max signal.riseSlew signal.fallSlew+penalty)
  return score

private def resizeChoices (ctx : Context) (s : State) (wire : Wire) (options : Options) : Except String (Array (Nat × Bool)) := do
  let cache := s.caches[0]!
  let mut choices : Array (Nat × Bool × Float) := #[]
  if let some index := cache.combIndex[wire]?.getD none then
    let inst := s.design.mapped.comb[index]!
    let old := ctx.lib.cells[inst.cell]!
    let before ← localScore ctx s wire inst.cell false
    for i in [:ctx.lib.cells.size] do
      let cell := ctx.lib.cells[i]!
      if i != inst.cell && cell.inputs.size == old.inputs.size && cell.truth == old.truth && cell.area ≥ old.area then
        let score ← localScore ctx s wire i false
        if score < before-0.000001 then choices := choices.push (i,false,score)
  else if let some index := cache.flopIndex[wire]?.getD none then
    let inst := s.design.mapped.flops[index]!
    let old := ctx.lib.seqCells[inst.cell]!
    let before ← localScore ctx s wire inst.cell true
    for i in [:ctx.lib.seqCells.size] do
      let cell := ctx.lib.seqCells[i]!
      if i != inst.cell && cell.area ≥ old.area &&
          cell.reset.map (fun r => (r.activeHigh,r.value)) == old.reset.map (fun r => (r.activeHigh,r.value)) then
        let score ← localScore ctx s wire i true
        if score < before-0.000001 then choices := choices.push (i,true,score)
  let sorted := choices.qsort fun a b => if a.2.2 == b.2.2 then a.1 < b.1 else a.2.2 < b.2.2
  return (sorted.extract 0 (min options.sizingTrials sorted.size)).map fun x => (x.1,x.2.1)

private def sizingTargets (s : State) (options : Options) : Array Wire := Id.run do
  let mut scores := Array.replicate s.design.mapped.source.nodes.size (0.0 : Float)
  for cache in s.caches do
    for v in cache.report.electrical do
      let value := 1000.0+max 0.0 (v.actual/max v.limit 0.000000001)*100.0
      scores := scores.set! v.wire (max scores[v.wire]! value)
    if cache.report.worstSetupSlackNs < 0.0 then
      for wire in NativeTimingV66.criticalCone cache 0.5 do
        let mut inputArrival := 0.0
        if let some i := cache.combIndex[wire]?.getD none then
          for pin in s.design.mapped.comb[i]!.inputs do
            inputArrival := max inputArrival (max cache.signals[pin]!.rise cache.signals[pin]!.fall)
        let output := cache.signals[wire]!
        let score := max 0.0 (max output.rise output.fall-inputArrival)+0.1*max output.riseSlew output.fallSlew
        scores := scores.set! wire (max scores[wire]! score)
  let driven := (Array.range scores.size).filter fun wire => scores[wire]! > 0.0 &&
    ((s.caches[0]!.combIndex[wire]?.getD none).isSome || (s.caches[0]!.flopIndex[wire]?.getD none).isSome)
  let sorted := driven.qsort fun a b => if scores[a]! == scores[b]! then a < b else scores[a]! > scores[b]!
  return sorted.extract 0 (min sorted.size options.sizingTargets)

-- Use one immutable timing snapshot to propose several independent
-- strength changes. Each group is committed only after all corners agree
-- with the normal objective and the existing hold guard remains in force.
private def batchRepair74 (ctx : Context) (initial : State) (options : Options) : Except String State := do
  let mut s := initial
  for round in [:options.sizingRounds] do
    if s.metrics.feasible then break
    let targets := sizingTargets s options
    let mut accepted := false
    for j in [:((targets.size + 9) / 10)] do
      let mut d := s.design
      let mut nc := 0
      let mut nf := 0
      for wire in targets.extract (j*10) (min targets.size (j*10+10)) do
        let choices ← resizeChoices ctx s wire options
        if let some (cell,ff) := choices[0]? then
          if ff then
            let some i := s.caches[0]!.flopIndex[wire]?.getD none | throw "physical repair: missing FF"
            d ← resizeFF ctx.lib d i cell
            nf := nf + 1
          else
            let some i := s.caches[0]!.combIndex[wire]?.getD none | throw "physical repair: missing cell"
            d ← resizeComb ctx.lib d i cell
            nc := nc + 1
      if nc+nf > 0 then
        let trial ← update ctx s d options
        if improvesState options.objective trial s then
          s := {trial with
            work := {trial.work with acceptedTrials := trial.work.acceptedTrials+1}
            changes := {s.changes with
              resizedComb := s.changes.resizedComb+nc
              resizedFlops := s.changes.resizedFlops+nf}}
          accepted := true
        else s := {s with work := {trial.work with rejectedTrials := trial.work.rejectedTrials+1}}
      if s.metrics.feasible then break
    s := {s with history := s.history.push (event s!"batch-sizing-{round+1}" s)}
    if !accepted then break
  return s


private def sizeRepair (ctx : Context) (s : State) (options : Options) : Except String State := do
  let mut s := s
  let mut stopped := false
  for round in [:options.sizingRounds] do
    if !stopped && !s.metrics.feasible then
      let targets := sizingTargets s options
      let mut accepted := 0
      for wire in targets do
        if !s.metrics.feasible then
          let choices ← resizeChoices ctx s wire options
          for (cell,isFF) in choices do
            if !s.metrics.feasible then
              let d ← if isFF then do
                  let some i := s.caches[0]!.flopIndex[wire]?.getD none | throw "physical repair: disappeared FF"
                  resizeFF ctx.lib s.design i cell
                else do
                  let some i := s.caches[0]!.combIndex[wire]?.getD none | throw "physical repair: disappeared cell"
                  resizeComb ctx.lib s.design i cell
              let candidate ← update ctx s d options
              if improvesState options.objective candidate s then
                s := {candidate with
                  work := {candidate.work with acceptedTrials := candidate.work.acceptedTrials+1}
                  changes := {s.changes with
                    resizedComb := s.changes.resizedComb+if isFF then 0 else 1
                    resizedFlops := s.changes.resizedFlops+if isFF then 1 else 0}}
                accepted := accepted+1
              else s := {s with work := {candidate.work with rejectedTrials := candidate.work.rejectedTrials+1}}
      s := {s with history := s.history.push (event s!"sizing-round-{round+1}" s)}
      if accepted == 0 then stopped := true
  return s

def run (mapping : NativeMappingV65.Result) (libraries : Array Library)
    (constraints : Constraints) (options : Options := {}) : Except String Result := do
  if options.objective != "area" && options.objective != "timing" then
    throw "physical repair: objective must be area or timing"
  if options.fanoutLimit < 2 || options.treeBranch < 2 || options.targetLoadPf ≤ 0.0 ||
    options.targetLoadPf.isNaN || options.targetLoadPf.isInf then
    throw "physical repair: invalid fanout/load options"
  let ctx ← context libraries constraints
  let design ← ofResult ctx.lib mapping
  let mut caches := #[]
  let mut work : Work := {}
  for corner in libraries do
    let cache ← NativeTimingV66.initialize ctx.lib corner design.mapped constraints
    caches := caches.push cache
    work := work.add cache.stats
  let initial := metrics ctx.lib design caches
  let base : State := {design,caches,metrics := initial,work}
  let mut best := {base with history := #[event "initial" base]}
  if options.enabled && !initial.feasible then
    let modes := if options.cloning then #[false,true] else #[false]
    for cloneMode in modes do
      let mut candidate := {base with work := best.work,history := best.history}
      if cloneMode then
        let (d,n) ← cloned ctx candidate options
        if n > 0 then
          candidate ← update ctx candidate d options
          candidate := {candidate with changes := {candidate.changes with clones := n}}
      if options.buffers then
        let (d,n) ← buffered ctx candidate options
        if n > 0 then
          candidate ← update ctx candidate d options
          candidate := {candidate with changes := {candidate.changes with buffers := n}}
      if candidate.work.trials > best.work.trials then
        candidate ← holdRepair ctx candidate options
        let label := if cloneMode then "clone-and-buffer" else "buffer-tree"
        let history := best.history.push (event label candidate)
        if improvesState options.objective candidate best then
          best := {candidate with history,work := {candidate.work with acceptedTrials := candidate.work.acceptedTrials+1}}
        else best := {best with history,work := {candidate.work with rejectedTrials := candidate.work.rejectedTrials+1}}
    if options.sizing then best ← if options.batch74 then batchRepair74 ctx best options else sizeRepair ctx best options
    best ← holdRepair ctx best options
    if !holdSafe best.metrics && holdSafe initial then
      best := {base with work := best.work,history := best.history.push (event "hold-guard-rollback" base)}
  let certificate ← checkFinal ctx.lib best.design options.workLimit
  return {
    library := ctx.lib,design := best.design,certificate,caches := best.caches
    metrics := best.metrics,initial,changes := best.changes,work := best.work
    history := best.history.push (event "admitted-final" best),options}

end LeanEDA.NativeRepairV66
