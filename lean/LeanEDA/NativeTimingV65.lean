import LeanEDA.NativeMappingV65

/-! Native graph-based, ideal-clock NLDM timing for a mapped standard-cell
circuit. The analysis keeps rise/fall and earliest/latest values separately.
Liberty conditional arcs are conservatively combined. There is no external
STA process. Recovery/removal, pulse width, interconnect and clock-tree timing
are outside this explicit model. -/
namespace LeanEDA.NativeTimingV65
open Backend NativeLibertyV65 NativeMappingV65

structure Constraints where
  periodNs : Float := 20.0
  inputDelayNs : Float := 2.0
  inputMinDelayNs : Float := 0.0
  outputDelayNs : Float := 2.0
  uncertaintyNs : Float := 0.2
  holdUncertaintyNs : Float := 0.05
  inputSlewNs : Float := 0.1
  clockSlewNs : Float := 0.1
  outputLoadPf : Float := 0.02
  deriving Inhabited, Repr

structure Endpoint where
  name : String
  kind : String
  wire : Wire
  arrivalNs : Float
  requiredNs : Float
  setupSlackNs : Float
  earliestNs : Float
  holdRequiredNs : Option Float := none
  holdSlackNs : Option Float := none
  deriving Inhabited, Repr

structure ElectricalViolation where
  wire : Wire
  cell : String
  kind : String
  actual : Float
  limit : Float
  deriving Inhabited, Repr

structure Report where
  library : String
  endpoints : Array Endpoint
  worstSetupSlackNs : Float
  worstHoldSlackNs : Option Float
  maxArrivalNs : Float
  maxSlewNs : Float
  capacitanceViolations : Nat
  slewViolations : Nat
  tableDomainExtrapolations : Nat
  conditionalArcEvaluations : Nat
  electrical : Array ElectricalViolation
  deriving Inhabited, Repr

private def hi (a b : Float) : Float := if a > b then a else b
private def lo (a b : Float) : Float := if a < b then a else b
private def huge : Float := 1000000000000.0

structure SignalTiming where
  rise : Float := 0.0
  fall : Float := 0.0
  earlyRise : Float := 0.0
  earlyFall : Float := 0.0
  riseSlew : Float := 0.0
  fallSlew : Float := 0.0
  earlyRiseSlew : Float := 0.0
  earlyFallSlew : Float := 0.0
  active : Bool := false
  deriving Inhabited, Repr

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
  let mut lower := t.lookupExtrapolated xlo ylo
  let mut upper := lower
  let mut clamps := 0
  for x in axisPoints t.x xlo xhi do
    for y in axisPoints t.y ylo yhi do
      let value := t.lookupExtrapolated x y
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

private def cornerCells (mappingLibrary corner : Library) (mapped : MappedCircuit) :
    Except String (Array CombCell × Array SeqCell) := do
  let combByName := corner.cells.foldl (fun (m : Std.HashMap String CombCell) c => m.insert c.name c) {}
  let seqByName := corner.seqCells.foldl (fun (m : Std.HashMap String SeqCell) c => m.insert c.name c) {}
  let mut comb := #[]
  for inst in mapped.comb do
    let some original := mappingLibrary.cells[inst.cell]? | throw "native STA: invalid mapping cell index"
    let some c := combByName[original.name]? | throw s!"native STA: cell {original.name} missing at corner {corner.name}"
    if c.inputs.map (·.name) != original.inputs.map (·.name) || c.truth != original.truth || c.output != original.output then
      throw s!"native STA: incompatible corner function or pin order for {original.name}"
    comb := comb.push c
  let mut seq := #[]
  for inst in mapped.flops do
    let some original := mappingLibrary.seqCells[inst.cell]? | throw "native STA: invalid sequential cell index"
    let some c := seqByName[original.name]? | throw s!"native STA: FF {original.name} missing at corner {corner.name}"
    if c.data != original.data || c.clock != original.clock || c.output != original.output then
      throw s!"native STA: incompatible corner FF interface for {original.name}"
    if c.reset.map (fun r => (r.pin,r.activeHigh,r.value)) != original.reset.map (fun r => (r.pin,r.activeHigh,r.value)) then
      throw s!"native STA: incompatible corner FF reset for {original.name}"
    seq := seq.push c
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

private def clockLaunch (cell : SeqCell) (load : Float × Float) (c : Constraints) :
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

private def propagate (cell : CombCell) (inst : CombInstance) (signals : Array SignalTiming)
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

private def ffConstraint (cell : SeqCell) (kind : String) (s : SignalTiming) (c : Constraints) :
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

def analyze (mappingLibrary corner : Library) (mapped : MappedCircuit) (c : Constraints := {}) :
    Except String Report := do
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
  let (comb,seq) ← cornerCells mappingLibrary corner mapped
  let loads ← cellLoad mapped comb seq c
  let mut signals := Array.replicate mapped.source.nodes.size ({} : SignalTiming)
  let mut clamps := 0; let mut conditional := 0
  let mut electrical := #[]
  for i in [:mapped.source.nodes.size] do
    if let .input _ _ := mapped.source.nodes[i]! then
      let isClock := mapped.source.flops.any (fun ff => ff.clock == i)
      signals := signals.set! i {
        rise := if isClock then 0.0 else c.inputDelayNs
        fall := if isClock then 0.0 else c.inputDelayNs
        earlyRise := if isClock then 0.0 else c.inputMinDelayNs
        earlyFall := if isClock then 0.0 else c.inputMinDelayNs
        riseSlew := if isClock then c.clockSlewNs else c.inputSlewNs
        fallSlew := if isClock then c.clockSlewNs else c.inputSlewNs
        earlyRiseSlew := if isClock then c.clockSlewNs else c.inputSlewNs
        earlyFallSlew := if isClock then c.clockSlewNs else c.inputSlewNs, active := true}
  for i in [:mapped.flops.size] do
    let ff := mapped.source.flops[mapped.flops[i]!.sourceIndex]!
    let cell := seq[i]!
    let (signal,n,cond) ← clockLaunch cell loads[ff.q]! c
    signals := signals.set! ff.q signal; clamps := clamps+n; conditional := conditional+cond
    electrical := electrical ++ checkElectrical ff.q cell.name (hi loads[ff.q]!.1 loads[ff.q]!.2) signal
      cell.maxCapacitance (cell.maxTransition.orElse (fun _ => corner.defaultMaxTransition))
  for i in [:mapped.comb.size] do
    let inst := mapped.comb[i]!
    let cell := comb[i]!
    let (signal,n,cond) ← propagate cell inst signals loads[inst.output]!
    signals := signals.set! inst.output signal; clamps := clamps+n; conditional := conditional+cond
    electrical := electrical ++ checkElectrical inst.output cell.name (hi loads[inst.output]!.1 loads[inst.output]!.2) signal
      cell.maxCapacitance (cell.maxTransition.orElse (fun _ => corner.defaultMaxTransition))
  -- A sink may impose a tighter slew limit than its driver or library default.
  -- Include every actual physical input, including FF clock and async reset.
  for i in [:mapped.comb.size] do
    let inst := mapped.comb[i]!
    let cell := comb[i]!
    for k in [:inst.inputs.size] do
      let wire := inst.inputs[k]!
      electrical := electrical ++ checkElectrical wire s!"{cell.name}/{cell.inputs[k]!.name}"
        0.0 signals[wire]! none cell.inputs[k]!.maxTransition
  for i in [:mapped.flops.size] do
    let inst := mapped.flops[i]!
    let cell := seq[i]!
    let ff := mapped.source.flops[inst.sourceIndex]!
    let mut connections := #[(cell.data,ff.d),(cell.clock,ff.clock)]
    if let some reset := cell.reset then
      if let some wire := inst.resetWire then connections := connections.push (reset.pin,wire)
    for (name,wire) in connections do
      let pin ← pinNamed cell.inputs name
      electrical := electrical ++ checkElectrical wire s!"{cell.name}/{name}" 0.0 signals[wire]! none pin.maxTransition
  let mut endpoints := #[]
  for port in mapped.source.outputs do
    for bit in [:port.bus.width] do
      let wire := port.bus.bits[bit]!
      let s := signals[wire]!
      if s.active then
        let a := hi s.rise s.fall
        let req := c.periodNs-c.outputDelayNs-c.uncertaintyNs
        endpoints := endpoints.push ⟨s!"{port.name}[{bit}]","output",wire,a,req,req-a,
          lo s.earlyRise s.earlyFall,none,none⟩
  for i in [:mapped.flops.size] do
    let inst := mapped.flops[i]!
    let ff := mapped.source.flops[inst.sourceIndex]!
    let cell := seq[i]!
    let s := signals[ff.d]!
    if s.active then
      let (sr,sf,n1) ← ffConstraint cell "setup_rising" s c
      let (hr,hf,n2) ← ffConstraint cell "hold_rising" s c
      clamps := clamps+n1+n2
      let slackRise := c.periodNs-c.uncertaintyNs-sr-s.rise
      let slackFall := c.periodNs-c.uncertaintyNs-sf-s.fall
      let criticalRise := slackRise <= slackFall
      let arrival := if criticalRise then s.rise else s.fall
      let req := c.periodNs-c.uncertaintyNs-(if criticalRise then sr else sf)
      let holdRise := s.earlyRise-hr-c.holdUncertaintyNs
      let holdFall := s.earlyFall-hf-c.holdUncertaintyNs
      let holdCriticalRise := holdRise <= holdFall
      endpoints := endpoints.push ⟨s!"ff_{inst.sourceIndex}/{cell.data}","register",ff.d,
        arrival,req,lo slackRise slackFall,
        (if holdCriticalRise then s.earlyRise else s.earlyFall),
        some ((if holdCriticalRise then hr else hf)+c.holdUncertaintyNs),some (lo holdRise holdFall)⟩
  let worstSetup := endpoints.foldl (fun a e => lo a e.setupSlackNs) c.periodNs
  let worstHold := endpoints.foldl (fun (a : Option Float) e => match a,e.holdSlackNs with
    | none,b => b | a,none => a | some a,some b => some (lo a b)) none
  return {
    library := corner.name,endpoints,worstSetupSlackNs := worstSetup,worstHoldSlackNs := worstHold
    maxArrivalNs := signals.foldl (fun a s => hi a (hi s.rise s.fall)) 0.0
    maxSlewNs := signals.foldl (fun a s => hi a (hi s.riseSlew s.fallSlew)) 0.0
    capacitanceViolations := (electrical.filter (fun e => e.kind == "capacitance_pf")).size
    slewViolations := (electrical.filter (fun e => e.kind == "transition_ns")).size
    tableDomainExtrapolations := clamps,conditionalArcEvaluations := conditional,electrical}

def floatJson (f : Float) : Lean.Json :=
  match Lean.Json.parse (toString f) with | .ok j => j | .error _ => .null

def Report.toJson (r : Report) : Lean.Json := Lean.Json.mkObj [
  ("schema",Lean.toJson "leaneda.native-nldm-timing.v65"),
  ("library",Lean.toJson r.library),
  ("time_unit",Lean.toJson "ns"),("capacitance_unit",Lean.toJson "pF"),
  ("model",Lean.toJson "graph-based rise/fall NLDM with edge-specific pin capacitance and slew-interval extrema over table knots; ideal clock/interconnect; conditional arcs combined; nearest-segment linear extrapolation; nonnegative slew"),
  ("unmodeled",Lean.toJson (["recovery/removal","minimum pulse width","clock skew/CTS","wire parasitics","crosstalk/OCV","IO hold constraints"] : List String)),
  ("worst_setup_slack_ns",floatJson r.worstSetupSlackNs),
  ("worst_register_hold_slack_ns",r.worstHoldSlackNs.map floatJson |>.getD .null),
  ("max_arrival_ns",floatJson r.maxArrivalNs),("max_slew_ns",floatJson r.maxSlewNs),
  ("setup_pass",Lean.toJson (decide (r.worstSetupSlackNs >= 0.0))),
  ("register_hold_pass",r.worstHoldSlackNs.map (fun x => Lean.toJson (decide (x >= 0.0))) |>.getD .null),
  ("capacitance_violations",Lean.toJson r.capacitanceViolations),
  ("slew_violations",Lean.toJson r.slewViolations),
  ("table_domain_extrapolations",Lean.toJson r.tableDomainExtrapolations),
  ("all_table_queries_in_characterized_domain",Lean.toJson (r.tableDomainExtrapolations == 0)),
  ("conditional_arc_evaluations",Lean.toJson r.conditionalArcEvaluations),
  ("endpoint_count",Lean.toJson r.endpoints.size),
  ("endpoints",Lean.Json.arr (r.endpoints.map fun e => Lean.Json.mkObj [
    ("name",Lean.toJson e.name),("kind",Lean.toJson e.kind),("wire",Lean.toJson e.wire),
    ("arrival_ns",floatJson e.arrivalNs),("required_ns",floatJson e.requiredNs),
    ("setup_slack_ns",floatJson e.setupSlackNs),("earliest_ns",floatJson e.earliestNs),
    ("hold_required_ns",e.holdRequiredNs.map floatJson |>.getD .null),
    ("hold_slack_ns",e.holdSlackNs.map floatJson |>.getD .null)])),
  ("electrical_violations",Lean.Json.arr (r.electrical.map fun e => Lean.Json.mkObj [
    ("wire",Lean.toJson e.wire),("cell",Lean.toJson e.cell),("kind",Lean.toJson e.kind),
    ("actual",floatJson e.actual),("limit",floatJson e.limit)]))]

end LeanEDA.NativeTimingV65
