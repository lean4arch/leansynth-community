import LeanEDA.NativeTimingV65

/-! Incremental ideal-clock NLDM timing on stable physical wire identifiers.

The timing view uses `MappedCircuit.comb` as the physical, topologically sorted
connection graph. Its `source.nodes` supply only input/constant/state markers;
this module makes no claim that the original NAND edges describe an ECO graph.
Physical functional equivalence is checked separately by NativePhysicalV66.

V65 is preserved as the independent full-analysis baseline. The NLDM formulas
below deliberately retain its edge loads, extrapolation, slew-interval extrema,
and conservative conditional-arc semantics. An update scans graph metadata but
only evaluates timing tables for invalidated drivers and their changed forward
cone. Cached endpoint constraints and electrical groups are also reused.
-/
namespace LeanEDA.NativeTimingV66
open Backend NativeLibertyV65 NativeMappingV65 NativeTimingV65

private def hi (a b : Float) : Float := if a > b then a else b
private def lo (a b : Float) : Float := if a < b then a else b
private def huge : Float := 1000000000000.0

private def measure (table : Option Table2D) (x y : Float) : Except String (Float × Nat) := do
  let some t := table | throw "native STA: a required Liberty timing table is missing"
  if t.values.isEmpty then throw "native STA: empty Liberty timing table"
  let value := t.lookupExtrapolated x y
  if value.isNaN || value.isInf then throw "native STA: non-finite table extrapolation"
  return (value, if t.inDomain x y then 0 else 1)

private def axisPoints (axis : Array Float) (a b : Float) : Array Float := Id.run do
  let lower := lo a b
  let upper := hi a b
  let mut out := #[lower]
  for value in axis do
    if value > lower && value < upper then out := out.push value
  if upper != lower then out := out.push upper
  return out

/-- Every bilinear patch reaches its extrema at a rectangle vertex. Include
all characterization knots inside the slew rectangle as well as its edges.
This remains valid for nonmonotone tables and avoids optimistic arrival/slew
merging at reconvergence. The guarantee is for the parsed, piecewise bilinear
NLDM model with the nearest boundary segment extended beyond each axis. -/
private def measureBox (table : Option Table2D) (xlo xhi ylo yhi : Float) :
    Except String (Float × Float × Nat) := do
  let some t := table | throw "native STA: a required Liberty timing table is missing"
  if t.values.isEmpty then throw "native STA: empty Liberty timing table"
  let first := t.lookupExtrapolated xlo ylo
  let mut lower := first
  if lower.isNaN || lower.isInf then throw "native STA: non-finite interval table extrapolation"
  if xlo == xhi && ylo == yhi then return (lower,lower,if t.inDomain xlo ylo then 0 else 1)
  let mut upper := lower
  let mut clamps := 0
  let ys := axisPoints t.y ylo yhi
  for x in axisPoints t.x xlo xhi do
    for y in ys do
      let value := if x == xlo && y == ylo then first else t.lookupExtrapolated x y
      if value.isNaN || value.isInf then throw "native STA: non-finite interval table extrapolation"
      lower := lo lower value
      upper := hi upper value
      if !t.inDomain x y then clamps := clamps+1
  return (lower,upper,clamps)

private def pinNamed (pins : Array Pin) (name : String) : Except String Pin :=
  match pins.find? (fun p => p.name == name) with
  | some p => .ok p
  | none => .error s!"native STA: cell has no pin '{name}'"

private def addLoad (loads : Array (Float × Float)) (wire : Wire) (rise fall : Float) : Array (Float × Float) :=
  let old := loads[wire]?.getD (0.0,0.0)
  loads.set! wire (old.1+rise,old.2+fall)

private def addPinLoad (loads : Array (Float × Float)) (wire : Wire) (pin : Pin) : Array (Float × Float) :=
  addLoad loads wire (pin.riseCapacitance.getD pin.capacitance) (pin.fallCapacitance.getD pin.capacitance)

/-- Resolve and validate each mapping-cell/corner-cell pair once. Unused
incompatible cells retain an error which is raised only if an instance uses
that cell, matching the V65 full analyzer's supported-corner semantics. -/
private def cornerRegistry (mappingLibrary corner : Library) :
    Array (Except String CombCell) × Array (Except String SeqCell) := Id.run do
  let combByName := corner.cells.foldl (fun (m : Std.HashMap String CombCell) c => m.insert c.name c) {}
  let seqByName := corner.seqCells.foldl (fun (m : Std.HashMap String SeqCell) c => m.insert c.name c) {}
  let comb := mappingLibrary.cells.map fun original => do
    let some c := combByName[original.name]? | throw s!"native STA: cell {original.name} missing at corner {corner.name}"
    if c.inputs.map (·.name) != original.inputs.map (·.name) || c.truth != original.truth || c.output != original.output then
      throw s!"native STA: incompatible corner function or pin order for {original.name}"
    return c
  let seq := mappingLibrary.seqCells.map fun original => do
    let some c := seqByName[original.name]? | throw s!"native STA: FF {original.name} missing at corner {corner.name}"
    if c.data != original.data || c.clock != original.clock || c.output != original.output then
      throw s!"native STA: incompatible corner FF interface for {original.name}"
    if c.reset.map (fun r => (r.pin,r.activeHigh,r.value)) != original.reset.map (fun r => (r.pin,r.activeHigh,r.value)) then
      throw s!"native STA: incompatible corner FF reset for {original.name}"
    return c
  return (comb,seq)

private def cornerCells (resolvedComb : Array (Except String CombCell))
    (resolvedSeq : Array (Except String SeqCell)) (mapped : MappedCircuit) :
    Except String (Array CombCell × Array SeqCell) := do
  let mut comb := #[]
  for inst in mapped.comb do
    let some resolved := resolvedComb[inst.cell]? | throw "native STA: invalid mapping cell index"
    comb := comb.push (← resolved)
  let mut seq := #[]
  for inst in mapped.flops do
    let some resolved := resolvedSeq[inst.cell]? | throw "native STA: invalid sequential cell index"
    seq := seq.push (← resolved)
  return (comb,seq)

private def related (arc : TimingArc) (pin : String) : Bool :=
  (arc.relatedPin.splitOn " ").contains pin

private def cellLoad (mapped : MappedCircuit) (comb : Array CombCell) (seq : Array SeqCell)
    (c : Constraints) : Except String (Array (Float × Float)) := do
  let mut loads := Array.replicate mapped.source.nodes.size ((0.0,0.0) : Float × Float)
  for i in [:mapped.comb.size] do
    let inst := mapped.comb[i]!
    let cell := comb[i]!
    for k in [:inst.inputs.size] do
      loads := addPinLoad loads inst.inputs[k]! cell.inputs[k]!
  for i in [:mapped.flops.size] do
    let inst := mapped.flops[i]!
    let cell := seq[i]!
    let ff := mapped.source.flops[inst.sourceIndex]!
    loads := addPinLoad loads ff.d (← pinNamed cell.inputs cell.data)
    loads := addPinLoad loads ff.clock (← pinNamed cell.inputs cell.clock)
    if let some r := cell.reset then
      let some wire := inst.resetWire | throw "native STA: missing FF reset wire"
      loads := addPinLoad loads wire (← pinNamed cell.inputs r.pin)
  for p in mapped.source.outputs do
    for wire in p.bus.bits do loads := addLoad loads wire c.outputLoadPf c.outputLoadPf
  return loads

def estimateLaunch (cell : SeqCell) (load : Float × Float) (c : Constraints) :
    Except String (SignalTiming × Nat × Nat) := do
  let mut r := -huge; let mut f := -huge
  let mut er := huge; let mut ef := huge
  let mut rs := 0.0; let mut fs := 0.0
  let mut ers := huge; let mut efs := huge
  let mut clamps := 0; let mut conditional := 0; let mut found := false
  for arc in cell.arcs do
    if related arc cell.clock && arc.timingType == "rising_edge" then
      let (dr,nr) ← measure arc.cellRise c.clockSlewNs load.1
      let (df,nf) ← measure arc.cellFall c.clockSlewNs load.2
      let (sr,nsr) ← measure arc.riseTransition c.clockSlewNs load.1
      let (sf,nsf) ← measure arc.fallTransition c.clockSlewNs load.2
      let sr := hi sr 0.0
      let sf := hi sf 0.0
      r := hi r dr; f := hi f df; er := lo er dr; ef := lo ef df
      rs := hi rs sr; fs := hi fs sf; ers := lo ers sr; efs := lo efs sf
      clamps := clamps + nr + nf + nsr + nsf
      if !arc.whenCondition.isEmpty then conditional := conditional + 1
      found := true
  if !found then throw s!"native STA: missing rising-edge clock-to-Q arcs in {cell.name}"
  let signal : SignalTiming := {
    rise := r, fall := f, earlyRise := er, earlyFall := ef
    riseSlew := rs, fallSlew := fs, earlyRiseSlew := ers, earlyFallSlew := efs, active := true }
  return (signal,clamps,conditional)

def estimateCell (cell : CombCell) (inst : CombInstance) (signals : Array SignalTiming)
    (load : Float × Float) : Except String (SignalTiming × Nat × Nat) := do
  let mut r := -huge; let mut f := -huge
  let mut er := huge; let mut ef := huge
  let mut rs := 0.0; let mut fs := 0.0
  let mut ers := huge; let mut efs := huge
  let mut clamps := 0; let mut conditional := 0; let mut anyActive := false
  for k in [:inst.inputs.size] do
    let s := signals[inst.inputs[k]!]!
    if s.active then
      let mut found := false
      for arc in cell.arcs do
        if related arc cell.inputs[k]!.name &&
            (arc.timingType.isEmpty || arc.timingType.startsWith "combinational") then
          let positive := arc.timingSense == "positive_unate"
          let negative := arc.timingSense == "negative_unate"
          for inputRise in [true,false] do
            for outputRise in [true,false] do
              if (!positive && !negative) || (positive && inputRise == outputRise) || (negative && inputRise != outputRise) then
                let arrival := if inputRise then s.rise else s.fall
                let early := if inputRise then s.earlyRise else s.earlyFall
                let slew := if inputRise then s.riseSlew else s.fallSlew
                let earlySlew := if inputRise then s.earlyRiseSlew else s.earlyFallSlew
                let dt := if outputRise then arc.cellRise else arc.cellFall
                let st := if outputRise then arc.riseTransition else arc.fallTransition
                let outputLoad := if outputRise then load.1 else load.2
                let (earlyDelay,delay,n1) ← measureBox dt earlySlew slew outputLoad outputLoad
                let (earlyTransition,transition,n2) ← measureBox st earlySlew slew outputLoad outputLoad
                let earlyTransition := hi earlyTransition 0.0
                let transition := hi transition 0.0
                clamps := clamps+n1+n2
                if outputRise then
                  r := hi r (arrival+delay); er := lo er (early+earlyDelay)
                  rs := hi rs transition; ers := lo ers earlyTransition
                else
                  f := hi f (arrival+delay); ef := lo ef (early+earlyDelay)
                  fs := hi fs transition; efs := lo efs earlyTransition
          if !arc.whenCondition.isEmpty then conditional := conditional+1
          found := true
      if !found then throw s!"native STA: missing combinational arc {cell.name}.{cell.inputs[k]!.name}"
      anyActive := true
  if !anyActive then return ({},clamps,conditional)
  if r == -huge || f == -huge then throw s!"native STA: missing output transition in {cell.name}"
  let signal : SignalTiming := {
    rise := r,fall := f,earlyRise := er,earlyFall := ef,riseSlew := rs,fallSlew := fs
    earlyRiseSlew := ers,earlyFallSlew := efs,active := true }
  return (signal,clamps,conditional)

def estimateConstraint (cell : SeqCell) (kind : String) (s : SignalTiming) (c : Constraints) :
    Except String (Float × Float × Nat) := do
  let pin ← pinNamed cell.inputs cell.data
  let mut rise := -huge; let mut fall := -huge; let mut found := false; let mut clamps := 0
  for arc in pin.arcs do
    if related arc cell.clock && arc.timingType == kind then
      let (_,r,nr) ← measureBox arc.riseConstraint c.clockSlewNs c.clockSlewNs s.earlyRiseSlew s.riseSlew
      let (_,f,nf) ← measureBox arc.fallConstraint c.clockSlewNs c.clockSlewNs s.earlyFallSlew s.fallSlew
      rise := hi rise r; fall := hi fall f; clamps := clamps+nr+nf; found := true
  if !found then throw s!"native STA: missing {kind} constraint in {cell.name}"
  return (rise,fall,clamps)

private def checkElectrical (wire : Wire) (name : String) (load : Float) (signal : SignalTiming)
    (maxCap maxSlew : Option Float) : Array ElectricalViolation := Id.run do
  let mut out := #[]
  if let some limit := maxCap then
    if load > limit then out := out.push ⟨wire,name,"capacitance_pf",load,limit⟩
  if let some limit := maxSlew then
    let actual := hi signal.riseSlew signal.fallSlew
    if signal.active && actual > limit then out := out.push ⟨wire,name,"transition_ns",actual,limit⟩
  return out

/-- Work performed by the last call, not a hypothetical affected-cone size.
`reusedComb` instances do not call `estimateCell` or perform an NLDM query.
Endpoint counts include inactive endpoint slots, which yield no report entry. -/
structure Statistics where
  fullInitialization : Bool := false
  evaluatedComb : Nat := 0
  reusedComb : Nat := 0
  evaluatedFlops : Nat := 0
  reusedFlops : Nat := 0
  evaluatedEndpoints : Nat := 0
  reusedEndpoints : Nat := 0
  evaluatedElectricalGroups : Nat := 0
  reusedElectricalGroups : Nat := 0
  changedLoads : Nat := 0
  changedSignals : Nat := 0
  deriving Repr, Inhabited

structure NodeRecord where
  signal : SignalTiming := {}
  extrapolations : Nat := 0
  conditionals : Nat := 0
  electrical : Array ElectricalViolation := #[]
  deriving Repr, Inhabited

structure EndpointRecord where
  endpoint : Option Endpoint := none
  extrapolations : Nat := 0
  deriving Repr, Inhabited

structure OutputRecord where
  name : String := ""
  wire : Wire := 0
  result : EndpointRecord := {}
  deriving Repr, Inhabited

/-- Library and constraints are fixed for the lifetime of one cache. Create
one cache per corner; use `initialize` for a changed library or constraints.
Wire-indexed public arrays expose the actual edge-specific physical load and
all eight arrival/slew bounds used for candidate selection. -/
structure Cache where
  mappingLibrary : Library
  corner : Library
  mapped : MappedCircuit
  constraints : Constraints
  resolvedComb : Array (Except String CombCell)
  resolvedSeq : Array (Except String SeqCell)
  signals : Array SignalTiming
  loads : Array (Float × Float)
  fanouts : Array (Array Wire)
  combIndex : Array (Option Nat)
  flopIndex : Array (Option Nat)
  nodeRecords : Array NodeRecord
  combSinkRecords : Array (Array ElectricalViolation)
  flopSinkRecords : Array (Array ElectricalViolation)
  registerRecords : Array EndpointRecord
  outputRecords : Array OutputRecord
  report : Report
  stats : Statistics
  deriving Repr, Inhabited

def sameSignal (a b : SignalTiming) : Bool :=
  a.active == b.active && a.rise == b.rise && a.fall == b.fall &&
  a.earlyRise == b.earlyRise && a.earlyFall == b.earlyFall &&
  a.riseSlew == b.riseSlew && a.fallSlew == b.fallSlew &&
  a.earlyRiseSlew == b.earlyRiseSlew && a.earlyFallSlew == b.earlyFallSlew

private def sameComb (a b : CombInstance) : Bool :=
  a.output == b.output && a.cell == b.cell && a.inputs == b.inputs

private def sameFlop (a b : FlopInstance) (af bf : DFF) : Bool :=
  a.sourceIndex == b.sourceIndex && a.cell == b.cell && a.resetWire == b.resetWire &&
  af.q == bf.q && af.d == bf.d && af.clock == bf.clock && af.asyncReset == bf.asyncReset

private def sameLoad (a b : Float × Float) : Bool := a.1 == b.1 && a.2 == b.2

private def validateConstraints (mapped : MappedCircuit) (c : Constraints) : Except String Unit := do
  if !([c.periodNs,c.inputDelayNs,c.inputMinDelayNs,c.outputDelayNs,c.uncertaintyNs,
      c.holdUncertaintyNs,c.inputSlewNs,c.clockSlewNs,c.outputLoadPf].all
      (fun x => !x.isNaN && !x.isInf)) then
    throw "native STA: timing constraints must be finite"
  if c.periodNs <= 0.0 || c.inputDelayNs < 0.0 || c.inputMinDelayNs < 0.0 ||
      c.outputDelayNs < 0.0 || c.inputSlewNs < 0.0 || c.clockSlewNs < 0.0 || c.outputLoadPf < 0.0 ||
      c.uncertaintyNs < 0.0 || c.holdUncertaintyNs < 0.0 then
    throw "native STA: invalid timing constraint"
  if c.inputMinDelayNs > c.inputDelayNs then
    throw "native STA: input minimum delay exceeds maximum delay"
  if (mapped.source.flops.toList.map (·.clock)).eraseDups.length > 1 then
    throw "native STA: this constraint model requires one primary-input clock"

private structure Graph where
  combIndex : Array (Option Nat)
  flopIndex : Array (Option Nat)
  fanouts : Array (Array Wire)

/-- This checks the physical timing graph, not the old NAND source topology.
A stable ID may be larger than a consumer's ID after buffer insertion. -/
private def graph (mapped : MappedCircuit) (comb : Array CombCell) (seq : Array SeqCell) :
    Except String Graph := do
  let count := mapped.source.nodes.size
  let mut ready := Array.replicate count false
  let mut combIndex := Array.replicate count (none : Option Nat)
  let mut flopIndex := Array.replicate count (none : Option Nat)
  let mut fanouts := Array.replicate count (#[] : Array Wire)
  for w in [:count] do
    match mapped.source.nodes[w]! with
    | .input _ _ | .const _ => ready := ready.set! w true
    | _ => pure ()
  for i in [:mapped.flops.size] do
    let inst := mapped.flops[i]!
    let some ff := mapped.source.flops[inst.sourceIndex]? |
      throw "incremental STA: invalid FF source index"
    if ff.q >= count || ff.d >= count || ff.clock >= count then
      throw "incremental STA: FF wire outside physical graph"
    if ready[ff.q]! then throw "incremental STA: duplicate FF or primary driver"
    unless (match mapped.source.nodes[ff.clock]! with | .input _ _ => true | _ => false) do
      throw "incremental STA: clock must be a primary input"
    let cell := seq[i]!
    if cell.reset.isSome then
      let some wire := inst.resetWire | throw "native STA: missing FF reset wire"
      if wire >= count then throw "incremental STA: FF reset wire outside physical graph"
    ready := ready.set! ff.q true
    flopIndex := flopIndex.set! ff.q (some i)
  for i in [:mapped.comb.size] do
    let inst := mapped.comb[i]!
    if inst.output >= count || inst.inputs.any (· >= count) then
      throw "incremental STA: combinational wire outside physical graph"
    if inst.inputs.size != comb[i]!.inputs.size then
      throw "incremental STA: physical pin count differs from Liberty cell"
    if ready[inst.output]! then throw "incremental STA: duplicate physical driver"
    if inst.inputs.any (fun w => !ready[w]!) then
      throw "incremental STA: combinational graph is not in topological order or has an undriven input"
    for w in inst.inputs do
      fanouts := fanouts.set! w (fanouts[w]!.push inst.output)
    ready := ready.set! inst.output true
    combIndex := combIndex.set! inst.output (some i)
  for inst in mapped.flops do
    let ff := mapped.source.flops[inst.sourceIndex]!
    if !ready[ff.d]! then throw "incremental STA: undriven FF data"
    if let some w := inst.resetWire then
      if w >= count || !ready[w]! then throw "incremental STA: undriven FF reset"
  for p in mapped.source.outputs do
    for w in p.bus.bits do
      if w >= count || !ready[w]! then throw "incremental STA: undriven primary output"
  return {combIndex,flopIndex,fanouts}

private def inputSignal (isClock : Bool) (c : Constraints) : SignalTiming := {
  rise := if isClock then 0.0 else c.inputDelayNs
  fall := if isClock then 0.0 else c.inputDelayNs
  earlyRise := if isClock then 0.0 else c.inputMinDelayNs
  earlyFall := if isClock then 0.0 else c.inputMinDelayNs
  riseSlew := if isClock then c.clockSlewNs else c.inputSlewNs
  fallSlew := if isClock then c.clockSlewNs else c.inputSlewNs
  earlyRiseSlew := if isClock then c.clockSlewNs else c.inputSlewNs
  earlyFallSlew := if isClock then c.clockSlewNs else c.inputSlewNs
  active := true }

private def combSinks (inst : CombInstance) (cell : CombCell) (signals : Array SignalTiming) :
    Array ElectricalViolation := Id.run do
  let mut out := #[]
  for k in [:inst.inputs.size] do
    let wire := inst.inputs[k]!
    out := out ++ checkElectrical wire s!"{cell.name}/{cell.inputs[k]!.name}"
      0.0 signals[wire]! none cell.inputs[k]!.maxTransition
  return out

private def flopSinks (inst : FlopInstance) (ff : DFF) (cell : SeqCell) (signals : Array SignalTiming) :
    Except String (Array ElectricalViolation) := do
  let mut out := #[]
  let mut connections := #[(cell.data,ff.d),(cell.clock,ff.clock)]
  if let some reset := cell.reset then
    if let some wire := inst.resetWire then connections := connections.push (reset.pin,wire)
  for (name,wire) in connections do
    let pin ← pinNamed cell.inputs name
    out := out ++ checkElectrical wire s!"{cell.name}/{name}" 0.0 signals[wire]! none pin.maxTransition
  return out

private def outputEndpoint (name : String) (wire : Wire) (s : SignalTiming) (c : Constraints) : EndpointRecord :=
  if s.active then
    let a := hi s.rise s.fall
    let req := c.periodNs-c.outputDelayNs-c.uncertaintyNs
    {endpoint := some ⟨name,"output",wire,a,req,req-a,lo s.earlyRise s.earlyFall,none,none⟩}
  else {}

private def registerEndpoint (inst : FlopInstance) (ff : DFF) (cell : SeqCell)
    (s : SignalTiming) (c : Constraints) : Except String EndpointRecord := do
  if !s.active then return {}
  let (sr,sf,n1) ← estimateConstraint cell "setup_rising" s c
  let (hr,hf,n2) ← estimateConstraint cell "hold_rising" s c
  let slackRise := c.periodNs-c.uncertaintyNs-sr-s.rise
  let slackFall := c.periodNs-c.uncertaintyNs-sf-s.fall
  let criticalRise := slackRise <= slackFall
  let arrival := if criticalRise then s.rise else s.fall
  let req := c.periodNs-c.uncertaintyNs-(if criticalRise then sr else sf)
  let holdRise := s.earlyRise-hr-c.holdUncertaintyNs
  let holdFall := s.earlyFall-hf-c.holdUncertaintyNs
  let holdCriticalRise := holdRise <= holdFall
  return {
    endpoint := some ⟨s!"ff_{inst.sourceIndex}/{cell.data}","register",ff.d,
      arrival,req,lo slackRise slackFall,
      (if holdCriticalRise then s.earlyRise else s.earlyFall),
      some ((if holdCriticalRise then hr else hf)+c.holdUncertaintyNs),some (lo holdRise holdFall)⟩
    extrapolations := n1+n2}

private def previousComb (old : Cache) (wire : Wire) : Option CombInstance := do
  let i ← old.combIndex[wire]?.getD none
  old.mapped.comb[i]?

private def previousFlop (old : Cache) (wire : Wire) : Option (FlopInstance × DFF) := do
  let i ← old.flopIndex[wire]?.getD none
  let inst ← old.mapped.flops[i]?
  let ff ← old.mapped.source.flops[inst.sourceIndex]?
  return (inst,ff)

private def unchangedSignal (old : Cache) (signals : Array SignalTiming) (wire : Wire) : Bool :=
  match old.signals[wire]?,signals[wire]? with
  | some a,some b => sameSignal a b
  | _,_ => false

private def unchangedLoad (old : Cache) (loads : Array (Float × Float)) (wire : Wire) : Bool :=
  match old.loads[wire]?,loads[wire]? with
  | some a,some b => sameLoad a b
  | _,_ => false

private def run (old : Option Cache) (mappingLibrary corner : Library)
    (mapped : MappedCircuit) (c : Constraints) : Except String Cache := do
  validateConstraints mapped c
  let previous := old.getD default
  let fresh := old.isNone
  let (resolvedComb,resolvedSeq) := if fresh then cornerRegistry mappingLibrary corner
    else (previous.resolvedComb,previous.resolvedSeq)
  let (comb,seq) ← cornerCells resolvedComb resolvedSeq mapped
  let g ← graph mapped comb seq
  let loads ← cellLoad mapped comb seq c
  let count := mapped.source.nodes.size
  let mut stats : Statistics := {fullInitialization := fresh}
  for w in [:count] do
    if fresh || !unchangedLoad previous loads w then stats := {stats with changedLoads := stats.changedLoads+1}
  let mut signals := Array.replicate count ({} : SignalTiming)
  let mut nodeRecords := Array.replicate count ({} : NodeRecord)
  let mut combSinkRecords := Array.replicate count (#[] : Array ElectricalViolation)
  let mut flopSinkRecords := Array.replicate count (#[] : Array ElectricalViolation)
  let mut registerRecords := Array.replicate count ({} : EndpointRecord)
  for w in [:count] do
    if let .input _ _ := mapped.source.nodes[w]! then
      signals := signals.set! w (inputSignal (mapped.source.flops.any (·.clock == w)) c)
  -- Load changes invalidate their driver, including FF clock-to-Q. They can
  -- therefore change every sibling fanout even when only one sink was resized.
  for i in [:mapped.flops.size] do
    let inst := mapped.flops[i]!
    let ff := mapped.source.flops[inst.sourceIndex]!
    let cell := seq[i]!
    let same := (previousFlop previous ff.q).any fun (oi,of) => sameFlop inst oi ff of
    let record ← if !fresh && same && unchangedLoad previous loads ff.q then do
      stats := {stats with reusedFlops := stats.reusedFlops+1}
      pure previous.nodeRecords[ff.q]!
    else do
      let (signal,n,cond) ← estimateLaunch cell loads[ff.q]! c
      stats := {stats with evaluatedFlops := stats.evaluatedFlops+1}
      pure {
        signal,extrapolations := n,conditionals := cond
        electrical := checkElectrical ff.q cell.name (hi loads[ff.q]!.1 loads[ff.q]!.2) signal
          cell.maxCapacitance (cell.maxTransition.orElse (fun _ => corner.defaultMaxTransition))}
    signals := signals.set! ff.q record.signal
    nodeRecords := nodeRecords.set! ff.q record
  -- Exact signal equality is the stopping rule; no delay tolerance is used.
  -- Traversing the topological metadata is inexpensive and supports inserted
  -- cells with later stable wire IDs without rebuilding or renumbering caches.
  for i in [:mapped.comb.size] do
    let inst := mapped.comb[i]!
    let cell := comb[i]!
    let same := (previousComb previous inst.output).any (sameComb inst)
    let inputsSame := inst.inputs.all (unchangedSignal previous signals)
    let record ← if !fresh && same && inputsSame && unchangedLoad previous loads inst.output then do
      stats := {stats with reusedComb := stats.reusedComb+1}
      pure previous.nodeRecords[inst.output]!
    else do
      let (signal,n,cond) ← estimateCell cell inst signals loads[inst.output]!
      stats := {stats with evaluatedComb := stats.evaluatedComb+1}
      pure {
        signal,extrapolations := n,conditionals := cond
        electrical := checkElectrical inst.output cell.name (hi loads[inst.output]!.1 loads[inst.output]!.2) signal
          cell.maxCapacitance (cell.maxTransition.orElse (fun _ => corner.defaultMaxTransition))}
    signals := signals.set! inst.output record.signal
    nodeRecords := nodeRecords.set! inst.output record
    let sinks := if !fresh && same && inputsSame then previous.combSinkRecords[inst.output]! else combSinks inst cell signals
    stats := if !fresh && same && inputsSame then {stats with reusedElectricalGroups := stats.reusedElectricalGroups+1}
      else {stats with evaluatedElectricalGroups := stats.evaluatedElectricalGroups+1}
    combSinkRecords := combSinkRecords.set! inst.output sinks
  let mut outputRecords := #[]
  let oldOutputs := previous.outputRecords.foldl
    (fun (m : Std.HashMap (String × Wire) OutputRecord) e => m.insert (e.name,e.wire) e) {}
  for port in mapped.source.outputs do
    for bit in [:port.bus.width] do
      let wire := port.bus.bits[bit]!
      let name := s!"{port.name}[{bit}]"
      let saved := oldOutputs[(name,wire)]?
      let result := if !fresh && saved.isSome && unchangedSignal previous signals wire then
        saved.get!.result
      else outputEndpoint name wire signals[wire]! c
      stats := if !fresh && saved.isSome && unchangedSignal previous signals wire then
        {stats with reusedEndpoints := stats.reusedEndpoints+1}
      else {stats with evaluatedEndpoints := stats.evaluatedEndpoints+1}
      outputRecords := outputRecords.push {name,wire,result}
  for i in [:mapped.flops.size] do
    let inst := mapped.flops[i]!
    let ff := mapped.source.flops[inst.sourceIndex]!
    let cell := seq[i]!
    let same := (previousFlop previous ff.q).any fun (oi,of) => sameFlop inst oi ff of
    let dataSame := unchangedSignal previous signals ff.d
    let result ← if !fresh && same && dataSame then do
      stats := {stats with reusedEndpoints := stats.reusedEndpoints+1}
      pure previous.registerRecords[ff.q]!
    else do
      stats := {stats with evaluatedEndpoints := stats.evaluatedEndpoints+1}
      registerEndpoint inst ff cell signals[ff.d]! c
    registerRecords := registerRecords.set! ff.q result
    let allSame := dataSame && unchangedSignal previous signals ff.clock &&
      (inst.resetWire.map (unchangedSignal previous signals) |>.getD true)
    let sinks ← if !fresh && same && allSame then do
      stats := {stats with reusedElectricalGroups := stats.reusedElectricalGroups+1}
      pure previous.flopSinkRecords[ff.q]!
    else do
      stats := {stats with evaluatedElectricalGroups := stats.evaluatedElectricalGroups+1}
      flopSinks inst ff cell signals
    flopSinkRecords := flopSinkRecords.set! ff.q sinks
  for w in [:count] do
    if fresh || !unchangedSignal previous signals w then stats := {stats with changedSignals := stats.changedSignals+1}
  -- Re-aggregate cached contributions in the V65 report order. This is a
  -- metadata reduction; it performs no timing table queries.
  let mut electrical := #[]
  let mut extrapolations := 0
  let mut conditionals := 0
  for inst in mapped.flops do
    let q := mapped.source.flops[inst.sourceIndex]!.q
    let record := nodeRecords[q]!
    electrical := electrical ++ record.electrical
    extrapolations := extrapolations+record.extrapolations
    conditionals := conditionals+record.conditionals
  for inst in mapped.comb do
    let record := nodeRecords[inst.output]!
    electrical := electrical ++ record.electrical
    extrapolations := extrapolations+record.extrapolations
    conditionals := conditionals+record.conditionals
  for inst in mapped.comb do electrical := electrical ++ combSinkRecords[inst.output]!
  for inst in mapped.flops do
    electrical := electrical ++ flopSinkRecords[mapped.source.flops[inst.sourceIndex]!.q]!
  let mut endpoints := #[]
  for r in outputRecords do
    if let some e := r.result.endpoint then endpoints := endpoints.push e
  for inst in mapped.flops do
    let record := registerRecords[mapped.source.flops[inst.sourceIndex]!.q]!
    extrapolations := extrapolations+record.extrapolations
    if let some e := record.endpoint then endpoints := endpoints.push e
  let worstSetup := endpoints.foldl (fun a e => lo a e.setupSlackNs) c.periodNs
  let worstHold := endpoints.foldl (fun (a : Option Float) e => match a,e.holdSlackNs with
    | none,b => b | a,none => a | some a,some b => some (lo a b)) none
  let report : Report := {
    library := corner.name,endpoints,worstSetupSlackNs := worstSetup,worstHoldSlackNs := worstHold
    maxArrivalNs := signals.foldl (fun a s => hi a (hi s.rise s.fall)) 0.0
    maxSlewNs := signals.foldl (fun a s => hi a (hi s.riseSlew s.fallSlew)) 0.0
    capacitanceViolations := (electrical.filter (fun e => e.kind == "capacitance_pf")).size
    slewViolations := (electrical.filter (fun e => e.kind == "transition_ns")).size
    tableDomainExtrapolations := extrapolations,conditionalArcEvaluations := conditionals,electrical}
  return {
    mappingLibrary,corner,mapped,constraints := c,resolvedComb,resolvedSeq,signals,loads,fanouts := g.fanouts
    combIndex := g.combIndex,flopIndex := g.flopIndex,nodeRecords,combSinkRecords,flopSinkRecords,
    registerRecords,outputRecords,report,stats}

def «initialize» (mappingLibrary corner : Library) (mapped : MappedCircuit) (c : Constraints := {}) :
    Except String Cache := run none mappingLibrary corner mapped c

/-- Reuse cached timing and endpoint records under structural ECOs. Every load
is resummed in physical pin order so floating point results match fresh STA;
only changed driver/load/input combinations invoke the NLDM evaluator. -/
def update (cache : Cache) (mapped : MappedCircuit) : Except String Cache :=
  run (some cache) cache.mappingLibrary cache.corner mapped cache.constraints

/-- Conservative fanin cone of all endpoints within `marginNs` of the worst
setup slack. This is a candidate-selection cone, not a sensitized timing path
or a claim of per-internal-pin backward required-time analysis. -/
def criticalCone (cache : Cache) (marginNs : Float := 0.0) : Array Wire := Id.run do
  let mut included := Array.replicate cache.signals.size false
  for e in cache.report.endpoints do
    if e.setupSlackNs <= cache.report.worstSetupSlackNs+marginNs then
      included := included.set! e.wire true
  for inst in cache.mapped.comb.reverse do
    if included[inst.output]! then
      for w in inst.inputs do included := included.set! w true
  return (Array.range included.size).filter (fun w => included[w]!)

private def sameOptionalFloat (a b : Option Float) : Bool := match a,b with
  | none,none => true
  | some a,some b => a == b
  | _,_ => false

private def sameEndpoint (a b : Endpoint) : Bool :=
  a.name == b.name && a.kind == b.kind && a.wire == b.wire &&
  a.arrivalNs == b.arrivalNs && a.requiredNs == b.requiredNs && a.setupSlackNs == b.setupSlackNs &&
  a.earliestNs == b.earliestNs && sameOptionalFloat a.holdRequiredNs b.holdRequiredNs &&
  sameOptionalFloat a.holdSlackNs b.holdSlackNs

private def sameElectrical (a b : ElectricalViolation) : Bool :=
  a.wire == b.wire && a.cell == b.cell && a.kind == b.kind && a.actual == b.actual && a.limit == b.limit

/-- Exact comparison, including endpoint edge choices and diagnostic ordering.
This deliberately does not round through a JSON float representation. -/
def checkReportEquivalent (a b : Report) : Except String Unit := do
  if a.library != b.library || a.worstSetupSlackNs != b.worstSetupSlackNs ||
      !sameOptionalFloat a.worstHoldSlackNs b.worstHoldSlackNs || a.maxArrivalNs != b.maxArrivalNs ||
      a.maxSlewNs != b.maxSlewNs || a.capacitanceViolations != b.capacitanceViolations ||
      a.slewViolations != b.slewViolations || a.tableDomainExtrapolations != b.tableDomainExtrapolations ||
      a.conditionalArcEvaluations != b.conditionalArcEvaluations then
    throw "incremental STA audit: report summary differs"
  if a.endpoints.size != b.endpoints.size then throw "incremental STA audit: endpoint count differs"
  for i in [:a.endpoints.size] do
    if !sameEndpoint a.endpoints[i]! b.endpoints[i]! then
      throw s!"incremental STA audit: endpoint {a.endpoints[i]!.name} differs"
  if a.electrical.size != b.electrical.size then throw "incremental STA audit: electrical count differs"
  for i in [:a.electrical.size] do
    if !sameElectrical a.electrical[i]! b.electrical[i]! then
      throw s!"incremental STA audit: electrical violation {i} differs"

def checkEquivalent (a b : Cache) : Except String Unit := do
  if a.signals.size != b.signals.size || a.loads.size != b.loads.size then
    throw "incremental STA audit: wire count differs"
  for w in [:a.signals.size] do
    if !sameSignal a.signals[w]! b.signals[w]! then
      throw s!"incremental STA audit: wire {w} signal differs"
    if !sameLoad a.loads[w]! b.loads[w]! then
      throw s!"incremental STA audit: wire {w} edge load differs"
  if a.fanouts != b.fanouts || a.combIndex != b.combIndex || a.flopIndex != b.flopIndex then
    throw "incremental STA audit: graph indices differ"
  checkReportEquivalent a.report b.report

/-- Explicit validation only. Neither `initialize` nor `update` calls this.
Fresh V66 checks all internal wire values; untouched V65 checks every reported
endpoint and electrical/domain diagnostic with independent full propagation. -/
def audit (cache : Cache) : Except String Unit := do
  let fresh ← NativeTimingV66.initialize cache.mappingLibrary cache.corner cache.mapped cache.constraints
  checkEquivalent cache fresh
  let baseline ← NativeTimingV65.analyze cache.mappingLibrary cache.corner cache.mapped cache.constraints
  checkReportEquivalent cache.report baseline

def Statistics.toJson (s : Statistics) : Lean.Json := Lean.Json.mkObj [
  ("full_initialization",Lean.toJson s.fullInitialization),
  ("evaluated_comb",Lean.toJson s.evaluatedComb),("reused_comb",Lean.toJson s.reusedComb),
  ("evaluated_flops",Lean.toJson s.evaluatedFlops),("reused_flops",Lean.toJson s.reusedFlops),
  ("evaluated_endpoints",Lean.toJson s.evaluatedEndpoints),("reused_endpoints",Lean.toJson s.reusedEndpoints),
  ("evaluated_electrical_groups",Lean.toJson s.evaluatedElectricalGroups),
  ("reused_electrical_groups",Lean.toJson s.reusedElectricalGroups),
  ("changed_loads",Lean.toJson s.changedLoads),("changed_signals",Lean.toJson s.changedSignals)]

end LeanEDA.NativeTimingV66

