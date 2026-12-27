import LeanEDA.NativeLibertyV65
import LeanEDA.Lut6Certificate
import LeanEDA.Lut6Mapping
import LeanEDA.Lut6Emission
import LeanEDA.Frontend

/-! Lean-native single-output standard-cell technology mapping. Library Boolean
functions are matched against actual source-DAG cuts, and the chosen cover is
independently admitted by the existing proved LUT truth-table checker. -/
namespace LeanEDA.NativeMappingV65
open Backend NativeLibertyV65

structure Options where
  recovery73 : Bool := false
  cutLimit : Nat := 12
  maxInputs : Nat := 4
  workLimit : Nat := 20000000
  objective : String := "area"
  inputSlewNs : Float := 0.1
  outputLoadPf : Float := 0.02
  deriving Repr, Inhabited

structure CombInstance where
  output : Wire
  cell : Nat
  /-- One physical wire per library input pin, in the library's pin order. -/
  inputs : Array Wire
  deriving Repr, Inhabited

structure FlopInstance where
  sourceIndex : Nat
  cell : Nat
  /-- Physical asynchronous-control wire, after an explicit INV if needed. -/
  resetWire : Option Wire := none
  deriving Repr, Inhabited

structure MappedCircuit where
  /-- The original DAG, optionally extended by reset-polarity inverter nodes.
  Its input/output ports and flop semantic records remain unchanged. -/
  source : Backend.Circuit
  originalNodeCount : Nat
  comb : Array CombInstance
  flops : Array FlopInstance
  deriving Repr, Inhabited

structure Result where
  original : Backend.Circuit
  circuit : MappedCircuit
  lut : Lut6.Circuit
  certificate : Lut6Certificate.Certified lut
  area : Float
  candidatePairs : Nat
  cutMatches : Nat
  primitiveFallbacks : Nat
  resetInverters : Nat

private def canonical (wires : Array Wire) : Array Wire :=
  ((wires.toList.mergeSort (· ≤ ·)).eraseDups).toArray

private def boundary (source : Backend.Circuit) (wires : Array Wire) : Array Wire :=
  canonical (wires.filter fun wire => match source.nodes[wire]? with
    | some (.const _) => false
    | _ => true)

private def insertAll (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertAll x ys).map (y :: ·)

private def permutations : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (permutations xs).flatMap (insertAll x)

private structure Match where
  cell : Nat
  order : Array Nat
  deriving Inhabited

private abbrev LibraryIndex := Std.HashMap (Nat × Nat) (Array Match)

private def permutedTruth (truth : Nat) (order : Array Nat) : Nat := Id.run do
  let mut result := 0
  for row in [0:2^order.size] do
    let mut original := 0
    for pin in [0:order.size] do
      if row.testBit order[pin]! then original := original + 2^pin
    if truth.testBit original then result := result + 2^row
  return result

private def indexLibrary (lib : Library) (maxInputs : Nat) : LibraryIndex := Id.run do
  let mut index : LibraryIndex := {}
  for i in [0:lib.cells.size] do
    let cell := lib.cells[i]!
    if cell.inputs.size > 0 && cell.inputs.size ≤ maxInputs then
      -- Equal transformed functions of one physical cell have the same Boolean
      -- cover. Keep a deterministic representative; timing is evaluated later.
      let mut seen : Std.HashSet Nat := {}
      for permutation in permutations (List.range cell.inputs.size) do
        let order := permutation.toArray
        let truth := permutedTruth cell.truth order
        if !seen.contains truth then
          seen := seen.insert truth
          let key := (cell.inputs.size,truth)
          index := index.insert key ((index[key]?.getD #[]).push ⟨i,order⟩)
  return index

private def primitive (lib : Library) (arity truth : Nat) : Except String Nat := do
  let mut selected : Option Nat := none
  for i in [0:lib.cells.size] do
    let cell := lib.cells[i]!
    if cell.inputs.size == arity && cell.truth == truth then
      if selected.isNone || cell.area < lib.cells[selected.getD i]!.area then
        selected := some i
  match selected with
  | some i => return i
  | none => throw s!"native-map: library lacks {arity}-input primitive truth {truth}"

/-- Fixed operating-point estimate used only for candidate ranking. Final
arrival and slew propagation uses the actual mapped loads in NativeTimingV65. -/
def estimatedCellDelay (cell : CombCell) (slew load : Float) : Float := Id.run do
  let mut delay := 0.0
  for arc in cell.arcs do
    if let some table := arc.cellRise then delay := max delay (table.lookup slew load)
    if let some table := arc.cellFall then delay := max delay (table.lookup slew load)
  return delay

private structure Candidate where
  inst : CombInstance
  leaves : Array Wire
  flow : Float
  arrival : Float
  fallback : Bool := false
  deriving Inhabited

private def better (options : Options) (a b : Candidate) : Bool :=
  if options.objective == "timing" then
    a.arrival < b.arrival || (a.arrival == b.arrival && a.flow < b.flow)
  else
    a.flow < b.flow || (a.flow == b.flow && a.arrival < b.arrival)

private def score (lib : Library) (delays : Array Float) (references : Array Nat)
    (flows arrivals : Array Float) (inst : CombInstance) (leaves : Array Wire)
    (fallback : Bool := false) : Candidate := Id.run do
  let cell := lib.cells[inst.cell]!
  let mut flow := cell.area
  let mut arrival := 0.0
  for pin in leaves do
    flow := flow + (flows[pin]?.getD 0.0) / Float.ofNat (max 1 (references[pin]?.getD 0))
    arrival := max arrival (arrivals[pin]?.getD 0.0)
  return {
    inst,leaves,flow,
    arrival := arrival + delays[inst.cell]!,
    fallback}

private def roots (mapped : MappedCircuit) : List Wire :=
  Backend.liveRoots mapped.source ++ mapped.flops.toList.filterMap (·.resetWire)

private def liveMask (mapped : MappedCircuit) : Array Bool :=
  Backend.propagateLive mapped.source.nodes mapped.source.nodes.size
    ((roots mapped).foldl Backend.markLive (Array.replicate mapped.source.nodes.size false))

private def fanouts (mapped : MappedCircuit) (live : Array Bool) : Array Nat := Id.run do
  let mut refs := Array.replicate mapped.source.nodes.size 0
  for wire in roots mapped do refs := refs.set! wire ((refs[wire]?.getD 0)+1)
  for wire in [0:mapped.source.nodes.size] do
    if live[wire]?.getD false then
      if let .nand a b := mapped.source.nodes[wire]! then
        refs := refs.set! a ((refs[a]?.getD 0)+1)
        if a != b then refs := refs.set! b ((refs[b]?.getD 0)+1)
  return refs

-- Sorted unique leaves. Abort a pair as soon as its union cannot enter
-- the retained set, without allocating lists or a full rejected cut.
private def mergeBounded (left right : Array Wire) (limit : Nat) : Option (Array Wire) := Id.run do
  if left.size > limit || right.size > limit then return none
  -- A full cut is feasible only if the other is a subset.
  if left.size == limit then
    if right.size == limit then return if left == right then some left else none
    for x in right do
      if !left.contains x then return none
    return some left
  if right.size == limit then
    for x in left do
      if !right.contains x then return none
    return some right
  if left.isEmpty then return some right
  if right.isEmpty then return some left
  let mut i := 0
  let mut j := 0
  let mut result : Array Wire := Array.emptyWithCapacity limit
  for _ in [:limit] do
    if i ≥ left.size && j ≥ right.size then break
    let x := if i ≥ left.size then right[j]! else
             if j ≥ right.size then left[i]! else min left[i]! right[j]!
    result := result.push x
    if i < left.size && left[i]! == x then i := i+1
    if j < right.size && right[j]! == x then j := j+1
  return if i == left.size && j == right.size then some result else none

private def retainCut (limit : Nat) (cuts : Array (Array Wire))
    (candidate : Array Wire) : Array (Array Wire) := Id.run do
  if cuts.size ≥ limit && candidate.size ≥ cuts.back!.size then return cuts
  if cuts.any (fun a => a.size == candidate.size && a == candidate) then return cuts
  if cuts.isEmpty || cuts.back!.size ≤ candidate.size then return cuts.push candidate
  let mut result := Array.emptyWithCapacity (min limit (cuts.size + 1))
  let mut inserted := false
  for old in cuts do
    if !inserted && candidate.size < old.size then
      result := result.push candidate
      inserted := true
    if result.size == limit then break
    result := result.push old
  if !inserted then result := result.push candidate
  return result

-- Small tree speculation only. All selected implementations are still
-- checked by Lut6Certificate over the original source. Revert to the DAG
-- algorithm on reconvergence overflow or malformed cones.
private def masks70 : Array UInt64 :=
  #[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,
    0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

private partial def eval70 (nodes : Array Backend.Node) (pins : Array Wire)
    (w : Wire) (budget : Nat) : Option (UInt64 × Nat) := do
  if budget == 0 then return ← none
  let fuel := budget-1
  for i in [:pins.size] do
    if pins[i]! == w then return (masks70[i]!, fuel)
  match nodes[w]? with
  | some (.const v) => return (if v then 0xffffffffffffffff else 0, fuel)
  | some (.nand a b) =>
    if a ≥ w || b ≥ w then return ← none
    let (x,r) ← eval70 nodes pins a fuel
    if a == b then return (~~~x,r)
    let (y,t) ← eval70 nodes pins b r
    return (~~~(x &&& y),t)
  | _ => none

private def coneTruth (source : Backend.Circuit) (wire : Wire) (leaves : Array Wire)
    (fuel : Nat) : Except String (Nat × Nat) := do
  let budget := min fuel 96
  if leaves.size ≤ 6 then
    if let some (value,rest) := eval70 source.nodes leaves wire budget then
      let k := leaves.size
      let mask : UInt64 := if k == 4 then 65535 else if k == 3 then 255 else
        if k == 2 then 15 else if k == 1 then 3 else if k == 0 then 1 else
        if k == 5 then 0xffffffff else 0xffffffffffffffff
      return ((value &&& mask).toNat,budget-rest)
  let (remaining,trace) ← Lut6Certificate.discover source.nodes leaves.toList fuel [(wire,false)] {} []
  let some cache := Lut6Tables.computeTrace source.nodes leaves.toList trace {} |
    throw "native-map: cut truth traversal failed"
  let some truth := cache[wire]? | throw "native-map: cut truth root missing"
  return (truth.toNat % 2^(2^leaves.size),fuel-remaining)

private structure Enumeration where
  choices : Array (Array (Array Wire)) := #[]
  best : Array (Option Candidate) := #[]
  flows : Array Float := #[]
  arrivals : Array Float := #[]
  work : Nat := 0
  pairs : Nat := 0
  matchedCount : Nat := 0
  fallbacks : Nat := 0

/-- Transfer all enumeration buffers before the first update. -/
@[noinline] private def store73 (choices : Array (Array (Array Wire)))
    (best : Array (Option Candidate)) (flows arrivals : Array Float)
    (cuts : Array (Array Wire)) (wire : Wire) (chosen : Candidate)
    (work pairs matchedCount fallbacks : Nat) : Enumeration :=
  {
      choices := choices.push (cuts.push #[wire]),
      best := best.push (some chosen),flows := flows.push chosen.flow,
      arrivals := arrivals.push chosen.arrival,work,pairs,matchedCount,
      fallbacks := fallbacks + (if chosen.fallback then 1 else 0)}

private def enumerateNode (mapped : MappedCircuit) (lib : Library) (options : Options)
    (index : LibraryIndex) (delays : Array Float) (inv nand : Nat) (live : Array Bool) (references : Array Nat)
    (wire : Wire) (state : Enumeration) : Except String Enumeration := do
  let source := mapped.source
  match source.nodes[wire]! with
  | .const _ => return {state with
      choices := state.choices.push #[#[]],
      best := state.best.push none,flows := state.flows.push 0.0,arrivals := state.arrivals.push 0.0}
  | .input _ _ | .state _ _ => return {state with
      choices := state.choices.push #[#[wire]],
      best := state.best.push none,flows := state.flows.push 0.0,arrivals := state.arrivals.push 0.0}
  | .nand a b =>
    if !(live[wire]?.getD false) then
      return {state with
        choices := state.choices.push #[],best := state.best.push none,
        flows := state.flows.push 0.0,arrivals := state.arrivals.push 0.0}
    let initial : CombInstance :=
      if a == b then ⟨wire,inv,#[a]⟩ else ⟨wire,nand,#[a,b]⟩
    let mut chosen := score lib delays references state.flows state.arrivals
      initial (boundary source initial.inputs) true
    let mut cuts : Array (Array Wire) := #[chosen.leaves]
    let mut work := state.work
    let mut pairs := state.pairs
    let leftCuts := state.choices[a]?.getD #[]
    let rightCuts := state.choices[b]?.getD #[]
    let count := leftCuts.size * rightCuts.size
    if work + count > options.workLimit then throw "native-map: cut search work limit exceeded"
    work := work + count
    pairs := pairs + count
    for left in leftCuts do
      if cuts.size ≥ options.cutLimit && left.size ≥ cuts.back!.size then continue
      for right in rightCuts do
        let room := if cuts.size < options.cutLimit then options.maxInputs else
          min options.maxInputs (cuts.back!.size-1)
        if left.size > room || right.size > room then continue
        if let some leaves := mergeBounded left right room then
          if leaves.size ≤ options.maxInputs then cuts := retainCut options.cutLimit cuts leaves
    let mut matchedCount := state.matchedCount
    for leaves in cuts do
      if !leaves.isEmpty then
        let (truth,used) ← coneTruth source wire leaves (options.workLimit-work)
        work := work+used
        for found in index[(leaves.size,truth)]?.getD #[] do
          if work ≥ options.workLimit then throw "native-map: cell matching work limit exceeded"
          work := work+1
          matchedCount := matchedCount+1
          let inst : CombInstance := ⟨wire,found.cell,found.order.map (fun i => leaves[i]!)⟩
          let candidate := score lib delays references state.flows state.arrivals inst leaves
          if better options candidate chosen then chosen := candidate
    return store73 state.choices state.best state.flows state.arrivals cuts wire chosen
      work pairs matchedCount state.fallbacks

private def enumerateLoop (mapped : MappedCircuit) (lib : Library) (options : Options)
    (index : LibraryIndex) (delays : Array Float) (inv nand : Nat) (live : Array Bool) (references : Array Nat) :
    Nat → Wire → Enumeration → Except String Enumeration
  | 0, _, state => .ok state
  | fuel+1, wire, state =>
    match enumerateNode mapped lib options index delays inv nand live references wire state with
    | .error message => .error message
    | .ok next => enumerateLoop mapped lib options index delays inv nand live references fuel (wire+1) next

private def cover (mapped : MappedCircuit) (best : Array (Option Candidate)) :
    Except String (Array CombInstance) := do
  let mut needed := (roots mapped).foldl Backend.markLive
    (Array.replicate mapped.source.nodes.size false)
  let mut result := #[]
  for reverse in [0:mapped.source.nodes.size] do
    let wire := mapped.source.nodes.size-1-reverse
    if needed[wire]?.getD false then
      if let .nand _ _ := mapped.source.nodes[wire]! then
        let some chosen := best[wire]?.getD none | throw "native-map: missing cover choice"
        result := result.push chosen.inst
        for pin in chosen.leaves do needed := Backend.markLive needed pin
  return result.reverse

private def bindFlops (lib : Library) (source : Backend.Circuit) (inv : Nat) :
    Except String MappedCircuit := do
  let mut augmented := source
  let mut flops := #[]
  let mut inverses : Std.HashMap Wire Wire := {}
  for i in [0:source.flops.size] do
    let flop := source.flops[i]!
    let mut selected : Option Nat := none
    let mut bestArea := 0.0
    for j in [0:lib.seqCells.size] do
      let cell := lib.seqCells[j]!
      let compatible := match flop.asyncReset,cell.reset with
        | none,none => true
        | some (_,_,value),some reset => value == reset.value
        | _,_ => false
      if compatible then
        let inversionArea := match flop.asyncReset,cell.reset with
          | some (_,high,_),some reset => if high == reset.activeHigh then 0.0 else lib.cells[inv]!.area
          | _,_ => 0.0
        let area := cell.area+inversionArea
        if selected.isNone || area < bestArea then
          selected := some j
          bestArea := area
    let some chosen := selected | throw s!"native-map: no compatible physical DFF for state {i}"
    let cell := lib.seqCells[chosen]!
    let resetWire ← match flop.asyncReset,cell.reset with
      | none,none => pure none
      | some (wire,high,_),some reset => do
        if high == reset.activeHigh then pure (some wire)
        else if let some reused := inverses[wire]? then pure (some reused)
        else
          let added := augmented.nodes.size
          augmented := {augmented with nodes := augmented.nodes.push (.nand wire wire)}
          inverses := inverses.insert wire added
          pure (some added)
      | _,_ => throw "native-map: inconsistent DFF reset selection"
    flops := flops.push ⟨i,chosen,resetWire⟩
  return {source := augmented,originalNodeCount := source.nodes.size,comb := #[],flops}

/-- Reconstruct a LUT cell from a physical cell's parsed Boolean function and
actual pin connections. Constants and repeated pins are interpreted explicitly;
only distinct nonconstant source wires become independent cut variables. -/
def asLut (lib : Library) (mapped : MappedCircuit) : Except String Lut6.Circuit := do
  let mut cells := #[]
  for inst in mapped.comb do
    let some cell := lib.cells[inst.cell]? | throw "native-map: cell index out of range"
    if inst.inputs.size != cell.inputs.size then throw "native-map: physical pin count mismatch"
    if inst.inputs.any (fun wire => wire ≥ mapped.source.nodes.size) then
      throw "native-map: physical input wire out of range"
    let pins := boundary mapped.source inst.inputs
    if pins.size > 6 then throw "native-map: certificate boundary exceeds six variables"
    let mut truth := 0
    -- The 64-bit LUT repeats with period 2^arity, even for tied pins.
    let period := 2^pins.size
    let positions := inst.inputs.map fun wire => pins.toList.idxOf wire
    for row in [0:period] do
      let mut address := 0
      for pin in [0:inst.inputs.size] do
        let wire := inst.inputs[pin]!
        let value := match mapped.source.nodes[wire]? with
          | some (.const value) => value
          | _ => row.testBit positions[pin]!
        if value then address := address+2^pin
      if cell.truth.testBit address then truth := truth+2^row
    let mut width := period
    for _ in [:6-pins.size] do
      truth := truth ||| (truth <<< width)
      width := width*2
    cells := cells.push ⟨inst.output,pins,BitVec.ofNat 64 truth⟩
  return ⟨mapped.source,cells⟩

/-- Structural admission for the physical FF bindings, including polarity
conversion gates. Every original state bit has exactly one physical driver. -/
def check (lib : Library) (mapped : MappedCircuit) : Except String Unit := do
  Backend.check mapped.source
  if mapped.originalNodeCount > mapped.source.nodes.size then throw "native-map: invalid original size"
  if !mapped.source.initialValues.isEmpty then
    throw "native-map: ASIC initial state attributes are not supported"
  let mut outputs : Std.HashSet Wire := {}
  for inst in mapped.comb do
    if outputs.contains inst.output then throw "native-map: duplicate combinational driver"
    outputs := outputs.insert inst.output
    let some cell := lib.cells[inst.cell]? | throw "native-map: invalid cell index"
    if inst.inputs.size != cell.inputs.size then throw "native-map: invalid pin count"
  if mapped.flops.size != mapped.source.flops.size then throw "native-map: incomplete state mapping"
  let mut seen : Std.HashSet Nat := {}
  for inst in mapped.flops do
    if seen.contains inst.sourceIndex then throw "native-map: duplicate state mapping"
    seen := seen.insert inst.sourceIndex
    let some flop := mapped.source.flops[inst.sourceIndex]? | throw "native-map: invalid state index"
    let some cell := lib.seqCells[inst.cell]? | throw "native-map: invalid sequential cell"
    if cell.data == cell.clock then throw "native-map: conflicting clock and data pins"
    match flop.asyncReset,cell.reset,inst.resetWire with
    | none,none,none => pure ()
    | some (wire,high,value),some control,some physical =>
      if value != control.value then throw "native-map: physical reset value mismatch"
      if high == control.activeHigh then
        if physical != wire then throw "native-map: physical reset wire mismatch"
      else
        if physical < mapped.originalNodeCount then throw "native-map: reset inversion is not explicit"
        match mapped.source.nodes[physical]? with
        | some (.nand a b) =>
          if a != wire || b != wire || !outputs.contains physical then
            throw "native-map: reset inverter connection mismatch"
        | _ => throw "native-map: missing reset inverter"
    | _,_,_ => throw "native-map: asynchronous reset binding mismatch"
  let lut ← asLut lib mapped
  Lut6.check lut

private def sameNode : Backend.Node → Backend.Node → Bool
  | .const a,.const b => a == b
  | .input a i,.input b j => a == b && i == j
  | .state a i,.state b j => a == b && i == j
  | .nand a b,.nand c d => a == c && b == d
  | _,_ => false

private def samePort (a b : Backend.Port) : Bool :=
  a.name == b.name && a.bus.bits == b.bus.bits

private def sameFlop (a b : Backend.DFF) : Bool :=
  a.q == b.q && a.d == b.d && a.clock == b.clock && a.asyncReset == b.asyncReset

/-- Bind admission to the caller's actual circuit. The original source nodes,
ports, flop semantics and initialization records must remain exactly intact.
Only explicit inversions of original reset wires may be appended. -/
def checkOriginal (original : Backend.Circuit) (mapped : MappedCircuit) : Except String Unit := do
  let source := mapped.source
  if mapped.originalNodeCount != original.nodes.size || source.nodes.size < original.nodes.size then
    throw "native-map: original node wireBase size mismatch"
  if source.name != original.name || source.portOrder != original.portOrder ||
      source.initialValues != original.initialValues then throw "native-map: original metadata changed"
  if source.inputs.size != original.inputs.size || source.outputs.size != original.outputs.size ||
      source.flops.size != original.flops.size then throw "native-map: original interface size changed"
  for i in [0:original.nodes.size] do
    if !sameNode original.nodes[i]! source.nodes[i]! then throw "native-map: original source node changed"
  for i in [0:original.inputs.size] do
    if !samePort original.inputs[i]! source.inputs[i]! then throw "native-map: original input changed"
  for i in [0:original.outputs.size] do
    if !samePort original.outputs[i]! source.outputs[i]! then throw "native-map: original output changed"
  for i in [0:original.flops.size] do
    if !sameFlop original.flops[i]! source.flops[i]! then throw "native-map: original flop semantics changed"
  let resets := original.flops.toList.filterMap (fun flop => flop.asyncReset.map (fun r => r.1))
  for i in [original.nodes.size:source.nodes.size] do
    match source.nodes[i]! with
    | .nand a b =>
      if a != b || !resets.contains a then throw "native-map: unsupported source extension"
    | _ => throw "native-map: non-inverter source extension"

/-- Inverting a reset wire and its active level preserves the event predicate. -/
theorem reset_polarity_preserved (signal activeHigh : Bool) :
    ((!signal) == (!activeHigh)) = (signal == activeHigh) := by
  cases signal <;> cases activeHigh <;> rfl

/-- Mapping plus admission. No foreign executable is called. The returned
certificate proves each selected source cone for all assignments to its cut. -/
def map (lib : Library) (source : Backend.Circuit) (options : Options := {}) : Except String Result := do
  Backend.check source
  if options.cutLimit == 0 || options.cutLimit > 64 then throw "native-map: cutLimit must be 1..64"
  if options.maxInputs == 0 || options.maxInputs > 6 then throw "native-map: maxInputs must be 1..6"
  if options.objective != "area" && options.objective != "timing" then
    throw "native-map: objective must be area or timing"
  if options.workLimit == 0 then throw "native-map: workLimit must be positive"
  if !source.initialValues.isEmpty then throw "native-map: initial values require an explicit ASIC policy"
  let inv ← primitive lib 1 1
  let nand ← primitive lib 2 7
  let mapped ← bindFlops lib source inv
  let live := liveMask mapped
  let references := fanouts mapped live
  let index := indexLibrary lib options.maxInputs
  let delays := lib.cells.map fun cell => estimatedCellDelay cell options.inputSlewNs options.outputLoadPf
  let mut compact75 : LibraryIndex := {}
  for (key, variants) in index.toList do
    let some initial := variants[0]? | throw "empty cell cover"
    let mut best := initial
    for v in variants do
      let av := lib.cells[v.cell]!.area
      let ab := lib.cells[best.cell]!.area
      let dv := delays[v.cell]!
      let db := delays[best.cell]!
      if (if options.objective == "timing" then dv < db || (dv == db && av < ab)
          else av < ab || (av == ab && dv < db)) then best := v
    compact75 := compact75.insert key #[best]
  let index := compact75
  let enumeration ← enumerateLoop mapped lib options index delays inv nand live references mapped.source.nodes.size 0 {}
  let comb ← cover mapped enumeration.best
  -- Recompute area flow with the physical references of the selected cover.
  -- Enforce both an actual area decrease and an estimated endpoint guard.
  let mut selected := comb
  if options.recovery73 && enumeration.work * 2 < options.workLimit then
    let mut refs := Array.replicate mapped.source.nodes.size 0
    for w in roots mapped do refs := refs.set! w (refs[w]! + 1)
    for inst in comb do
      for w in inst.inputs do refs := refs.set! w (refs[w]! + 1)
    let budget := { options with workLimit := options.workLimit - enumeration.work }
    if let .ok alt := enumerateLoop mapped lib budget index delays inv nand live refs mapped.source.nodes.size 0 {} then
      let trial ← cover mapped alt.best
      let total := fun (cs : Array CombInstance) => cs.foldl (fun a z => a + lib.cells[z.cell]!.area) 0.0
      let mut safe := true
      for w in roots mapped do
        if alt.arrivals[w]! > enumeration.arrivals[w]! * 1.02 + 0.01 then safe := false
      if safe && total trial < total comb then selected := trial
  let mapped := {mapped with comb := selected}
  checkOriginal source mapped
  check lib mapped
  let lut ← asLut lib mapped
  let certificate ← Lut6Certificate.certify lut options.workLimit
  let mut area := 0.0
  for inst in mapped.comb do area := area+lib.cells[inst.cell]!.area
  for inst in mapped.flops do area := area+lib.seqCells[inst.cell]!.area
  return {
    original := source,circuit := mapped,lut,certificate,area,candidatePairs := enumeration.pairs,
    cutMatches := enumeration.matchedCount,primitiveFallbacks := enumeration.fallbacks,
    resetInverters := mapped.source.nodes.size-source.nodes.size}

private def identifier (name : String) : String :=
  let first := name.toList.head?
  let firstOkay := first.any (fun c => c.isAlpha || c == '_' || c == '$')
  if firstOkay && name.toList.all (fun c => c.isAlphanum || c == '_' || c == '$') then name
  else "\\" ++ name ++ " "

private def plainIdentifier (name : String) : Bool :=
  name.toList.head?.any (fun c => c.isAlpha || c == '_' || c == '$') &&
    name.toList.all (fun c => c.isAlphanum || c == '_' || c == '$')

private structure ReadbackDecl where
  name : String
  dir : Option RTL.Dir
  width : Option (RTL.Expr × RTL.Expr)
  deriving BEq

private structure ReadbackInstance where
  cell : String
  name : String
  pins : Array (String × RTL.Expr)
  deriving BEq

/-- Parse the actual emitted bytes using the independent RTL parser. Check all
port declarations, wire declarations, continuous assignments and cell pins;
reject any procedural block, parameter override or additional driver. -/
def checkText (lib : Library) (mapped : MappedCircuit) (text : String) : Except String Unit := do
  let modules ← RTL.parse text
  if modules.size != 1 then throw "native-map readback: expected exactly one module"
  let module := modules[0]!
  let source := mapped.source
  let names := if source.portOrder.isEmpty then (source.inputs++source.outputs).map (·.name)
    else source.portOrder
  if module.name != source.name || module.ports != names || !module.params.isEmpty then
    throw "native-map readback: module interface mismatch"
  let wireBase := Lut6Emission.wirePrefix source
  let wire := fun id : Nat => wireBase ++ toString id
  let expr := fun id : Nat => RTL.Expr.ident (wire id)
  let mut expectedDecls : Array ReadbackDecl := #[]
  for port in source.inputs do
    expectedDecls := expectedDecls.push ⟨port.name,some .input,
      some (.lit (port.bus.width-1) none,.lit 0 none)⟩
  for port in source.outputs do
    expectedDecls := expectedDecls.push ⟨port.name,some .output,
      some (.lit (port.bus.width-1) none,.lit 0 none)⟩
  let driven := mapped.comb.foldl (fun set inst => set.insert inst.output) ({} : Std.HashSet Wire)
  let mut expectedAssignments : Array (RTL.Expr × RTL.Expr) := #[]
  for i in [0:source.nodes.size] do
    match source.nodes[i]! with
    | .const value =>
      expectedDecls := expectedDecls.push ⟨wire i,none,none⟩
      expectedAssignments := expectedAssignments.push (expr i,.lit (if value then 1 else 0) (some 1))
    | .input name bit =>
      expectedDecls := expectedDecls.push ⟨wire i,none,none⟩
      expectedAssignments := expectedAssignments.push (expr i,.index (.ident name) (.lit bit none))
    | .state _ _ => expectedDecls := expectedDecls.push ⟨wire i,none,none⟩
    | .nand _ _ => if driven.contains i then expectedDecls := expectedDecls.push ⟨wire i,none,none⟩
  let mut expectedInstances : Array ReadbackInstance := #[]
  for inst in mapped.comb do
    let some cell := lib.cells[inst.cell]? | throw "native-map readback: invalid library cell"
    let mut pins := #[(cell.output,expr inst.output)]
    for i in [0:cell.inputs.size] do pins := pins.push (cell.inputs[i]!.name,expr inst.inputs[i]!)
    expectedInstances := expectedInstances.push ⟨cell.name,wireBase++"cell"++toString inst.output,pins⟩
  for inst in mapped.flops do
    let some flop := source.flops[inst.sourceIndex]? | throw "native-map readback: invalid flop"
    let some cell := lib.seqCells[inst.cell]? | throw "native-map readback: invalid sequential cell"
    let mut pins := #[(cell.output,expr flop.q)]
    for pin in cell.inputs do
      if pin.name == cell.clock then pins := pins.push (pin.name,expr flop.clock)
      else if pin.name == cell.data then pins := pins.push (pin.name,expr flop.d)
      else if let some reset := cell.reset then
        if pin.name != reset.pin then throw "native-map readback: unknown sequential pin"
        let some resetWire := inst.resetWire | throw "native-map readback: reset not bound"
        pins := pins.push (pin.name,expr resetWire)
      else throw "native-map readback: unknown DFF input"
    expectedInstances := expectedInstances.push ⟨cell.name,wireBase++"ff"++toString inst.sourceIndex,pins⟩
  for port in source.outputs do
    for bit in [0:port.bus.width] do
      expectedAssignments := expectedAssignments.push
        (.index (.ident port.name) (.lit bit none),expr port.bus.bits[bit]!)
  let mut declarations : Array ReadbackDecl := #[]
  let mut assignments : Array (RTL.Expr × RTL.Expr) := #[]
  let mut instances : Array ReadbackInstance := #[]
  for item in module.items do
    match item with
    | .decl decl =>
      if decl.kind != "wire" || decl.signed || decl.unpacked.isSome || decl.init.isSome then
        throw "native-map readback: unexpected declaration semantics"
      declarations := declarations.push ⟨decl.name,decl.dir,decl.width⟩
    | .assign left right => assignments := assignments.push (left,right)
    | .inst cell name parameters pins =>
      if !parameters.isEmpty then throw "native-map readback: unexpected cell parameters"
      instances := instances.push ⟨cell,name,pins⟩
    | _ => throw "native-map readback: unexpected module item"
  if declarations != expectedDecls then throw "native-map readback: declaration mismatch"
  if assignments != expectedAssignments then throw "native-map readback: assignment mismatch"
  if instances != expectedInstances then throw "native-map readback: cell or pin mismatch"

/-- Emit physical library instances. Sequential cells are instantiated directly;
there are no behavioral always blocks, technology placeholders or subprocesses. -/
def verilog (lib : Library) (mapped : MappedCircuit) : Except String String := do
  check lib mapped
  let verifiedLut ← asLut lib mapped
  let _ ← Lut6Certificate.certify verifiedLut
  if !plainIdentifier mapped.source.name ||
      !(mapped.source.inputs++mapped.source.outputs).all (fun p => plainIdentifier p.name) then
    throw "native-map: physical readback currently requires plain Verilog identifiers"
  let source := mapped.source
  let names := if source.portOrder.isEmpty then (source.inputs++source.outputs).map (·.name)
    else source.portOrder
  let wireBase := Lut6Emission.wirePrefix source
  let wire := fun id : Nat => wireBase ++ toString id
  let mut text := "// LeanSynth 0.65.0: native Liberty-mapped standard cells\n" ++
    s!"module {identifier source.name}({String.intercalate ", " (names.toList.map identifier)});\n"
  for port in source.inputs do
    text := text ++ s!"  input [{port.bus.width-1}:0] {identifier port.name};\n"
  for port in source.outputs do
    text := text ++ s!"  output [{port.bus.width-1}:0] {identifier port.name};\n"
  let driven := mapped.comb.foldl (fun set inst => set.insert inst.output) ({} : Std.HashSet Wire)
  for i in [0:source.nodes.size] do
    match source.nodes[i]! with
    | .const value => text := text ++ s!"  wire {wire i};\n  assign {wire i} = 1'b{if value then 1 else 0};\n"
    | .input name bit => text := text ++ s!"  wire {wire i};\n  assign {wire i} = {identifier name}[{bit}];\n"
    | .state _ _ => text := text ++ s!"  wire {wire i};\n"
    | .nand _ _ => if driven.contains i then text := text ++ s!"  wire {wire i};\n"
  for inst in mapped.comb do
    let cell := lib.cells[inst.cell]!
    let mut pins := #[s!".{identifier cell.output}({wire inst.output})"]
    for pin in [0:cell.inputs.size] do
      pins := pins.push s!".{identifier cell.inputs[pin]!.name}({wire inst.inputs[pin]!})"
    text := text ++ s!"  {identifier cell.name} {wireBase}cell{inst.output} ({String.intercalate ", " pins.toList});\n"
  for inst in mapped.flops do
    let flop := source.flops[inst.sourceIndex]!
    let cell := lib.seqCells[inst.cell]!
    let mut pins := #[s!".{identifier cell.output}({wire flop.q})"]
    for pin in cell.inputs do
      let value ← if pin.name == cell.data then pure flop.d
        else if pin.name == cell.clock then pure flop.clock
        else match cell.reset,inst.resetWire with
          | some control,some reset =>
            if pin.name == control.pin then pure reset
            else throw s!"native-map: unsupported sequential pin {pin.name}"
          | _,_ => throw s!"native-map: unsupported sequential pin {pin.name}"
      pins := pins.push s!".{identifier pin.name}({wire value})"
    text := text ++ s!"  {identifier cell.name} {wireBase}ff{inst.sourceIndex} ({String.intercalate ", " pins.toList});\n"
  for port in source.outputs do
    for bit in [0:port.bus.width] do
      text := text ++ s!"  assign {identifier port.name}[{bit}] = {wire port.bus.bits[bit]!};\n"
  let finalText := text ++ "endmodule\n"
  checkText lib mapped finalText
  return finalText

end LeanEDA.NativeMappingV65
