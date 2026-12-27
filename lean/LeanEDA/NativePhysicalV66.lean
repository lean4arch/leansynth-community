import LeanEDA.NativeMappingV65
import LeanEDA.Lut6Proofs

/-! Checked post-mapping physical transformations. Physical wire identifiers
remain stable. The source NAND graph is an alias extension of a certified
anchor; actual physical connectivity is independently ordered and checked.
Neither source wire order nor an optimizer's claimed origin is trusted. -/
namespace LeanEDA.NativePhysicalV66
open Backend NativeLibertyV65 NativeMappingV65

deriving instance BEq, DecidableEq for CombInstance

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

structure Design where
  reference : Backend.Circuit
  anchor : MappedCircuit
  mapped : MappedCircuit
  /-- An anchor semantic wire for every physical net. Pure NAND helpers have
  no physical driver and deliberately have no claimed semantic origin. -/
  origins : Array (Option Wire)
  deriving Inhabited

inductive Sink where
  | comb (index pin : Nat)
  | data (ffIndex : Nat)
  | reset (ffIndex : Nat)
  | output (port bit : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

def origin (d : Design) (wire : Wire) : Option Wire :=
  (d.origins[wire]?).getD none

def toTimingMapped (d : Design) : MappedCircuit := d.mapped

def initialDesign (lib : Library) (reference : Backend.Circuit)
    (anchor : MappedCircuit) : Except String Design := do
  NativeMappingV65.checkOriginal reference anchor
  NativeMappingV65.check lib anchor
  let lut ← NativeMappingV65.asLut lib anchor
  let _ ← Lut6Certificate.certify lut
  return {
    reference := reference
    anchor := anchor
    mapped := anchor
    origins := (Array.range anchor.source.nodes.size).map some}

def ofResult (lib : Library) (result : NativeMappingV65.Result) : Except String Design :=
  initialDesign lib result.original result.circuit

private def checkedOrigin (d : Design) (wire : Wire) : Except String Wire := do
  let some source := origin d wire | throw s!"physical-v66: wire {wire} has no semantic origin"
  if source ≥ d.anchor.source.nodes.size then throw "physical-v66: semantic origin out of range"
  return source

/-- Append a real BUF net. The source alias uses two NAND inversions of the
anchor wire, independent of the proposed physical connection. Final admission
checks that the actual input really denotes this anchor wire. -/
def appendBuffer (lib : Library) (d : Design) (sourceWire cellIndex : Nat) :
    Except String (Design × Wire) := do
  let some cell := lib.cells[cellIndex]? | throw "physical-v66: invalid buffer cell"
  if cell.inputs.size != 1 || cell.truth != 2 then
    throw "physical-v66: buffer must have exactly the Boolean identity function"
  let semantic ← checkedOrigin d sourceWire
  let helper := d.mapped.source.nodes.size
  let output := helper+1
  let source := {d.mapped.source with
    nodes := (d.mapped.source.nodes.push (.nand semantic semantic)).push (.nand helper helper)}
  let mapped := {d.mapped with
    source := source
    comb := d.mapped.comb.push ⟨output,cellIndex,#[sourceWire]⟩}
  return ({d with mapped,origins := (d.origins.push none).push (some semantic)},output)

/-- Clone one combinational driver; the original gate and its wire remain.
The appended source NAND copies the anchor equation, not an untrusted newly
rewired equation. No sequential state is duplicated. -/
def cloneComb (lib : Library) (d : Design) (combIndex : Nat) :
    Except String (Design × Wire) := do
  let some inst := d.mapped.comb[combIndex]? | throw "physical-v66: invalid clone index"
  if inst.cell ≥ lib.cells.size then throw "physical-v66: invalid clone cell"
  let semantic ← checkedOrigin d inst.output
  let some (.nand a b) := d.anchor.source.nodes[semantic]? |
    throw "physical-v66: cloning requires an anchor combinational output"
  let output := d.mapped.source.nodes.size
  let source := {d.mapped.source with nodes := d.mapped.source.nodes.push (.nand a b)}
  let mapped := {d.mapped with source,comb := d.mapped.comb.push {inst with output}}
  return ({d with mapped,origins := d.origins.push (some semantic)},output)

def resizeComb (lib : Library) (d : Design) (index newCell : Nat) : Except String Design := do
  let some inst := d.mapped.comb[index]? | throw "physical-v66: invalid resize index"
  let some before := lib.cells[inst.cell]? | throw "physical-v66: invalid previous cell"
  let some after := lib.cells[newCell]? | throw "physical-v66: invalid replacement cell"
  if before.inputs.size != after.inputs.size || before.truth != after.truth then
    throw "physical-v66: resizing changed the pin-ordered Boolean function"
  return {d with mapped := {d.mapped with comb := d.mapped.comb.set! index {inst with cell := newCell}}}

private def resetSignature (cell : SeqCell) : Option (Bool × Bool) :=
  cell.reset.map fun control => (control.activeHigh,control.value)

def resizeFF (lib : Library) (d : Design) (ffIndex newCell : Nat) : Except String Design := do
  let some inst := d.mapped.flops[ffIndex]? | throw "physical-v66: invalid FF resize index"
  let some before := lib.seqCells[inst.cell]? | throw "physical-v66: invalid previous FF"
  let some after := lib.seqCells[newCell]? | throw "physical-v66: invalid replacement FF"
  if resetSignature before != resetSignature after then
    throw "physical-v66: FF resizing changed reset polarity or value"
  return {d with mapped := {d.mapped with flops := d.mapped.flops.set! ffIndex {inst with cell := newCell}}}

/-- Pure batch edit. Indices remain stable until `topological` is called.
Semantic admission is deliberately performed on the complete final graph. -/
def reconnect (d : Design) (sink : Sink) (wire : Wire) : Except String Design := do
  if wire ≥ d.mapped.source.nodes.size then throw "physical-v66: sink wire is out of range"
  match sink with
  | .comb index pin =>
    let some inst := d.mapped.comb[index]? | throw "physical-v66: invalid sink cell"
    if pin ≥ inst.inputs.size then throw "physical-v66: invalid sink pin"
    return {d with mapped := {d.mapped with
      comb := d.mapped.comb.set! index {inst with inputs := inst.inputs.set! pin wire}}}
  | .data ffIndex =>
    let some inst := d.mapped.flops[ffIndex]? | throw "physical-v66: invalid FF sink"
    let some ff := d.mapped.source.flops[inst.sourceIndex]? | throw "physical-v66: invalid source FF"
    return {d with mapped := {d.mapped with source := {d.mapped.source with
      flops := d.mapped.source.flops.set! inst.sourceIndex {ff with d := wire}}}}
  | .reset ffIndex =>
    let some inst := d.mapped.flops[ffIndex]? | throw "physical-v66: invalid reset sink"
    if inst.resetWire.isNone then throw "physical-v66: FF has no asynchronous control"
    return {d with mapped := {d.mapped with
      flops := d.mapped.flops.set! ffIndex {inst with resetWire := some wire}}}
  | .output port bit =>
    let some p := d.mapped.source.outputs[port]? | throw "physical-v66: invalid output port"
    if bit ≥ p.bus.width then throw "physical-v66: invalid output bit"
    let p := {p with bus := Bus.ofArray (p.bus.bits.set! bit wire)}
    return {d with mapped := {d.mapped with source := {d.mapped.source with
      outputs := d.mapped.source.outputs.set! port p}}}

private def leafAt (source : Backend.Circuit) (wire : Wire) : Bool :=
  match source.nodes[wire]? with
  | some (.const _) | some (.input ..) | some (.state ..) => true
  | _ => false

/-- Order actual physical edges, allowing a new high-numbered buffer to feed
an old low-numbered gate. Wire identities never change. -/
def topological (d : Design) : Except String Design := do
  let source := d.mapped.source
  let cells := d.mapped.comb
  let mut drivers : Std.HashMap Wire Nat := {}
  for i in [:cells.size] do
    let output := cells[i]!.output
    if output ≥ source.nodes.size || leafAt source output then
      throw "physical-v66: invalid combinational output"
    if drivers.contains output then throw "physical-v66: duplicate physical driver"
    drivers := drivers.insert output i
  let mut counts := Array.replicate cells.size 0
  let mut users := Array.replicate cells.size (#[] : Array Nat)
  for i in [:cells.size] do
    for pin in cells[i]!.inputs do
      if pin ≥ source.nodes.size then throw "physical-v66: input wire out of range"
      if let some producer := drivers[pin]? then
        counts := counts.set! i (counts[i]!+1)
        users := users.set! producer (users[producer]!.push i)
      else if !leafAt source pin then throw "physical-v66: input has no physical driver"
  let mut queue := #[]
  for i in [:cells.size] do if counts[i]! == 0 then queue := queue.push i
  let mut result := #[]
  for cursor in [:cells.size] do
    if cursor < queue.size then
      let next := queue[cursor]!
      result := result.push cells[next]!
      for user in users[next]! do
        let remaining := counts[user]!-1
        counts := counts.set! user remaining
        if remaining == 0 then queue := queue.push user
  if result.size != cells.size then throw "physical-v66: combinational cycle"
  return {d with mapped := {d.mapped with comb := result}}

private def sameNode : Backend.Node → Backend.Node → Bool
  | .const a,.const b => a == b
  | .input a i,.input b j => a == b && i == j
  | .state a i,.state b j => a == b && i == j
  | .nand a b,.nand c d => a == c && b == d
  | _,_ => false

private def samePort (a b : Backend.Port) : Bool :=
  a.name == b.name && a.bus.bits == b.bus.bits

private def aliasNode (d : Design) (wire semantic : Wire) : Bool :=
  match d.mapped.source.nodes[wire]? with
  | some (.nand a b) =>
    (match d.anchor.source.nodes[semantic]? with
      | some (.nand x y) => a == x && b == y
      | _ => false) ||
    (a == b && match d.mapped.source.nodes[a]? with
      | some (.nand x y) => x == semantic && y == semantic
      | _ => false)
  | _ => false

def physicalRoots (d : Design) : List Wire :=
  Backend.liveRoots d.mapped.source ++ d.mapped.flops.toList.filterMap (·.resetWire)

/-- The structural gate binds the actual physical graph, semantic image,
original reference, ports and every sequential connection. It does not infer
correctness from an ECO label or optimizer success flag. -/
def checkShape (lib : Library) (d : Design) : Except String Unit := do
  NativeMappingV65.checkOriginal d.reference d.anchor
  NativeMappingV65.check lib d.anchor
  Backend.check d.mapped.source
  let old := d.anchor.source
  let source := d.mapped.source
  if old.nodes.size > source.nodes.size || d.origins.size != source.nodes.size then
    throw "physical-v66: invalid source/image sizes"
  if source.name != old.name || source.portOrder != old.portOrder ||
      source.initialValues != old.initialValues || d.mapped.originalNodeCount != d.anchor.originalNodeCount then
    throw "physical-v66: original metadata changed"
  if source.inputs.size != old.inputs.size || source.outputs.size != old.outputs.size ||
      source.flops.size != old.flops.size || d.mapped.flops.size != d.anchor.flops.size then
    throw "physical-v66: interface/state count changed"
  for i in [:old.nodes.size] do
    if !sameNode source.nodes[i]! old.nodes[i]! || origin d i != some i then
      throw "physical-v66: anchor NAND prefix or original image changed"
  for i in [old.nodes.size:source.nodes.size] do
    if let .nand _ _ := source.nodes[i]! then pure ()
    else throw "physical-v66: an ECO introduced an input or state leaf"
    if let some semantic := origin d i then
      if semantic ≥ old.nodes.size || !aliasNode d i semantic then
        throw "physical-v66: appended source is not an alias of its claimed anchor"
  for i in [:source.inputs.size] do
    if !samePort source.inputs[i]! old.inputs[i]! then throw "physical-v66: primary input identity changed"
  for i in [:source.outputs.size] do
    let a := source.outputs[i]!
    let b := old.outputs[i]!
    if a.name != b.name || a.bus.width != b.bus.width then throw "physical-v66: output interface changed"
    for bit in [:a.bus.width] do
      if (← checkedOrigin d a.bus.bits[bit]!) != b.bus.bits[bit]! then
        throw "physical-v66: output semantic image mismatch"
  for i in [:source.flops.size] do
    let a := source.flops[i]!
    let b := old.flops[i]!
    if a.q != b.q || a.clock != b.clock || a.asyncReset != b.asyncReset then
      throw "physical-v66: state identity, clock or logical reset changed"
    if (← checkedOrigin d a.d) != b.d then throw "physical-v66: FF data image mismatch"
  let mut seenStates : Std.HashSet Nat := {}
  for i in [:d.mapped.flops.size] do
    let a := d.mapped.flops[i]!
    let b := d.anchor.flops[i]!
    if a.sourceIndex != b.sourceIndex || seenStates.contains a.sourceIndex then
      throw "physical-v66: physical FF identity changed"
    seenStates := seenStates.insert a.sourceIndex
    let some target := lib.seqCells[a.cell]? | throw "physical-v66: invalid physical FF cell"
    let some before := lib.seqCells[b.cell]? | throw "physical-v66: invalid anchor FF cell"
    if resetSignature target != resetSignature before then
      throw "physical-v66: physical FF reset polarity/value changed"
    if target.data == target.clock || target.inputs.any (fun pin =>
        pin.name != target.data && pin.name != target.clock &&
        !(target.reset.any fun reset => reset.pin == pin.name)) then
      throw "physical-v66: unsupported FF pin interface"
    match a.resetWire,b.resetWire with
    | none,none => pure ()
    | some actual,some expected =>
      if (← checkedOrigin d actual) != expected then throw "physical-v66: FF reset image mismatch"
    | _,_ => throw "physical-v66: missing or extra asynchronous control"
  let mut available := source.nodes.map Lut6.isLeaf
  let mut driven : Std.HashSet Wire := {}
  for inst in d.mapped.comb do
    let some cell := lib.cells[inst.cell]? | throw "physical-v66: invalid physical cell"
    if cell.inputs.size != inst.inputs.size || inst.inputs.size > 6 then
      throw "physical-v66: physical pin count mismatch"
    if inst.output ≥ source.nodes.size || leafAt source inst.output || driven.contains inst.output then
      throw "physical-v66: invalid or duplicate output driver"
    let _ ← checkedOrigin d inst.output
    for pin in inst.inputs do
      let _ ← checkedOrigin d pin
      if !(available[pin]?.getD false) then throw "physical-v66: physical order/driver violation"
    driven := driven.insert inst.output
    available := available.set! inst.output true
  for root in physicalRoots d do
    let _ ← checkedOrigin d root
    if !(available[root]?.getD false) then throw "physical-v66: missing observable physical driver"

/-- Total semantic image used in propositions. Admission rejects any actually
used wire whose optional image is missing, so the default is never a witness. -/
def imageWire (d : Design) (wire : Wire) : Wire := (origin d wire).getD 0

def cellValue (lib : Library) (inst : CombInstance) (values : Wire → Bool) : Bool :=
  (lib.cells[inst.cell]!).truth.testBit (LeanEDA.bitsValue (inst.inputs.toList.map values))

def LocalImage (lib : Library) (d : Design) (inst : CombInstance) : Prop :=
  ∀ (sourceValues physicalValues : Wire → Bool),
    DagProofs.Realizes d.anchor.source.nodes sourceValues →
    (∀ pin ∈ inst.inputs.toList, physicalValues pin = sourceValues (imageWire d pin)) →
    cellValue lib inst physicalValues = sourceValues (imageWire d inst.output)

/-- Construct the truth table after substituting the actual physical pin
origins. Distinct physical copies of one logical wire share one table variable. -/
def substitutedTable (truth : Nat) (logicalInputs pins : List Wire) : BitVec 64 :=
  (BitVec.ofBoolListLE ((List.range 64).map fun row =>
    truth.testBit (LeanEDA.bitsValue (logicalInputs.map fun wire => row.testBit (pins.idxOf wire))))).setWidth 64

theorem substitutedTable_bit (truth : Nat) (logicalInputs pins : List Wire)
    (row : Nat) (bound : row < 64) :
    (substitutedTable truth logicalInputs pins).getLsbD row =
      truth.testBit (LeanEDA.bitsValue (logicalInputs.map fun wire => row.testBit (pins.idxOf wire))) := by
  simp only [substitutedTable,BitVec.getLsbD_setWidth,BitVec.getLsb_ofBoolListLE,
    List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range bound,
    bound,decide_true,Bool.true_and]
  rfl

theorem substitutedTable_value (truth : Nat) (logicalInputs pins : List Wire)
    (width : pins.length ≤ 6)
    (boundaries : ∀ wire ∈ logicalInputs, pins[pins.idxOf wire]? = some wire)
    (values : Wire → Bool) :
    (substitutedTable truth logicalInputs pins).getLsbD (Lut6Tables.address pins values) =
      truth.testBit (LeanEDA.bitsValue (logicalInputs.map values)) := by
  rw [substitutedTable_bit _ _ _ _ (Lut6Tables.address_bound pins width values)]
  congr 2
  apply List.map_congr_left
  intro wire member
  have variableFact := Lut6Tables.variableTable_address pins width values (pins.idxOf wire) wire
    (boundaries wire member)
  rw [Lut6Tables.variableTable_bit _ _ (Lut6Tables.address_bound pins width values)] at variableFact
  exact variableFact

structure CellCertificate (lib : Library) (d : Design) (inst : CombInstance) where
  semantic : Lut6.Cell
  table : Lut6Tables.CertifiedTable d.anchor.source.nodes semantic.inputs.toList semantic.output semantic.init
  correct : LocalImage lib d inst

def certifyCell (lib : Library) (d : Design) (inst : CombInstance) (fuel : Nat) :
    Except String (CellCertificate lib d inst × Nat) := do
  let logicalInputs := inst.inputs.toList.map (imageWire d)
  let pins := logicalInputs.eraseDups
  if width : pins.length ≤ 6 then
    if boundaries : ∀ wire ∈ logicalInputs, pins[pins.idxOf wire]? = some wire then
      let truth := (lib.cells[inst.cell]!).truth
      let semantic : Lut6.Cell := ⟨imageWire d inst.output,pins.toArray,
        substitutedTable truth logicalInputs pins⟩
      let (table,remaining) ← Lut6Certificate.certifyCell d.anchor.source.nodes semantic fuel
      let correct : LocalImage lib d inst := by
        intro sourceValues physicalValues source agreement
        have connection : inst.inputs.toList.map physicalValues = logicalInputs.map sourceValues := by
          change inst.inputs.toList.map physicalValues =
            (inst.inputs.toList.map (imageWire d)).map sourceValues
          rw [List.map_map]
          exact List.map_congr_left agreement
        have equal := substitutedTable_value truth logicalInputs pins width boundaries sourceValues
        have functional := table.correct sourceValues source
        simp only [semantic,List.toList_toArray] at functional
        change (lib.cells[inst.cell]!).truth.testBit
          (LeanEDA.bitsValue (inst.inputs.toList.map physicalValues)) = _
        rw [connection]
        exact equal.symm.trans functional
      return (⟨semantic,table,correct⟩,remaining)
    else throw "physical-v66: truth substitution has an unbound semantic pin"
  else throw "physical-v66: semantic cut exceeds six inputs"

abbrev Drivers := Std.HashMap Wire CombInstance

structure CheckedDrivers (lib : Library) (d : Design) (cells : List CombInstance) where
  map : Drivers
  valid : ∀ wire inst, map[wire]? = some inst →
    inst ∈ cells ∧ inst.output = wire ∧ LocalImage lib d inst

def CheckedDrivers.empty (lib : Library) (d : Design) (cells : List CombInstance) :
    CheckedDrivers lib d cells := ⟨{},by intro wire inst lookup; simp at lookup⟩

def CheckedDrivers.insert {lib : Library} {d : Design} {cells : List CombInstance}
    (drivers : CheckedDrivers lib d cells) (inst : CombInstance)
    (member : inst ∈ cells) (correct : LocalImage lib d inst) :
    CheckedDrivers lib d cells :=
  ⟨drivers.map.insert inst.output inst,by
    intro wire actual lookup
    rw [Std.HashMap.getElem?_insert] at lookup
    split at lookup
    · next same =>
      have same : inst.output = wire := eq_of_beq same
      cases lookup
      exact ⟨member,same,correct⟩
    · exact drivers.valid wire actual lookup⟩

structure CheckedBatch (lib : Library) (d : Design) (cells goal : List CombInstance) where
  drivers : CheckedDrivers lib d cells
  complete : ∀ inst ∈ goal, LocalImage lib d inst

def certifyCellsLoop (lib : Library) (d : Design) (cells goal : List CombInstance) :
    (todo : List CombInstance) → (∀ inst ∈ todo, inst ∈ cells) →
    CheckedDrivers lib d cells →
    (∀ inst ∈ goal, inst ∉ todo → LocalImage lib d inst) →
    Nat → Except String (CheckedBatch lib d cells goal × Nat)
  | [], _, drivers, prior, fuel => .ok (⟨drivers,fun inst member => prior inst member (by simp)⟩,fuel)
  | inst :: rest, members, drivers, prior, fuel => do
    let (certificate,remaining) ← certifyCell lib d inst fuel
    let next := drivers.insert inst (members inst (by simp)) certificate.correct
    certifyCellsLoop lib d cells goal rest
      (fun later member => members later (List.mem_cons_of_mem _ member)) next (by
        intro actual member absent
        by_cases same : actual = inst
        · subst actual; exact certificate.correct
        · exact prior actual member (by simpa only [List.mem_cons,not_or,same,false_or] using absent)) remaining

def Available (d : Design) (drivers : Drivers) (wire : Wire) : Prop :=
  if leafAt d.anchor.source wire then True else drivers[wire]?.isSome = true

instance (d : Design) (drivers : Drivers) (wire : Wire) : Decidable (Available d drivers wire) := by
  unfold Available
  infer_instance

abbrev Ranks := Std.HashMap Wire Nat

def rankOf (ranks : Ranks) (wire : Wire) : Nat := (ranks[wire]?).getD 0

def physicalRanks (d : Design) : Ranks := Id.run do
  let mut ranks : Ranks := {}
  for i in [:d.mapped.comb.size] do
    ranks := ranks.insert d.mapped.comb[i]!.output (i+1)
  return ranks

def Cover (d : Design) (drivers : Drivers) (ranks : Ranks) : Prop :=
  (∀ inst ∈ d.mapped.comb.toList, ∀ pin ∈ inst.inputs.toList,
    rankOf ranks pin < rankOf ranks inst.output ∧ Available d drivers pin) ∧
  ∀ root ∈ physicalRoots d, Available d drivers root

instance (d : Design) (drivers : Drivers) (ranks : Ranks) : Decidable (Cover d drivers ranks) := by
  unfold Cover
  infer_instance

def outputImages (ports : Array Backend.Port) (image : Wire → Wire) : List (String × List Wire) :=
  ports.toList.map fun port => (port.name,port.bus.bits.toList.map image)

structure StateFormula where
  q : Wire
  d : Wire
  clock : Wire
  control : Option (Wire × Bool × Bool)
  deriving BEq, DecidableEq

def StateFormula.mapWires (image : Wire → Wire) (formula : StateFormula) : StateFormula :=
  ⟨image formula.q,image formula.d,image formula.clock,
    formula.control.map (fun (wire,high,value) => (image wire,high,value))⟩

def StateFormula.roots (formula : StateFormula) : List Wire :=
  [formula.q,formula.d,formula.clock] ++ formula.control.toList.map (·.1)

def StateFormula.value (formula : StateFormula) (values : Wire → Bool) (edge : Bool) : Bool :=
  let ordinary := if edge then values formula.d else values formula.q
  match formula.control with
  | none => ordinary
  | some (wire,high,value) => if values wire == high then value else ordinary

def stateFormulas (lib : Library) (mapped : MappedCircuit) : List StateFormula :=
  mapped.flops.toList.map fun inst =>
    let ff := mapped.source.flops[inst.sourceIndex]!
    let cell := lib.seqCells[inst.cell]!
    ⟨ff.q,ff.d,ff.clock,match cell.reset,inst.resetWire with
      | some reset,some wire => some (wire,reset.activeHigh,reset.value)
      | _,_ => none⟩

def OutputBinding (d : Design) : Prop :=
  outputImages d.mapped.source.outputs (imageWire d) = outputImages d.anchor.source.outputs id

def StateBinding (lib : Library) (d : Design) : Prop :=
  (stateFormulas lib d.mapped).map (StateFormula.mapWires (imageWire d)) = stateFormulas lib d.anchor

def StateCover (lib : Library) (d : Design) (drivers : Drivers) : Prop :=
  ∀ formula ∈ stateFormulas lib d.mapped, ∀ wire ∈ formula.roots, Available d drivers wire

instance (d : Design) : Decidable (OutputBinding d) := by unfold OutputBinding; infer_instance
instance (lib : Library) (d : Design) : Decidable (StateBinding lib d) := by unfold StateBinding; infer_instance
instance (lib : Library) (d : Design) (drivers : Drivers) : Decidable (StateCover lib d drivers) := by
  unfold StateCover
  infer_instance

structure Certified (lib : Library) (d : Design) where
  shape : checkShape lib d = .ok ()
  anchorLut : Lut6.Circuit
  anchorCertificate : Lut6Certificate.Certified anchorLut
  drivers : CheckedDrivers lib d d.mapped.comb.toList
  complete : ∀ inst ∈ d.mapped.comb.toList, LocalImage lib d inst
  ranks : Ranks
  covered : Cover d drivers.map ranks
  outputBinding : OutputBinding d
  stateBinding : StateBinding lib d
  stateCover : StateCover lib d drivers.map

def checkFinal (lib : Library) (d : Design) (workLimit : Nat := 20000000) :
    Except String (Certified lib d) :=
  match shape : checkShape lib d with
  | .error message => .error message
  | .ok () => do
    let anchorLut ← NativeMappingV65.asLut lib d.anchor
    let anchorCertificate ← Lut6Certificate.certify anchorLut workLimit
    let cells := d.mapped.comb.toList
    let (batch,_) ← certifyCellsLoop lib d cells cells cells (fun _ member => member)
      (CheckedDrivers.empty lib d cells) (fun _ member absent => False.elim (absent member)) workLimit
    let ranks := physicalRanks d
    if covered : Cover d batch.drivers.map ranks then
      if outputBinding : OutputBinding d then
        if stateBinding : StateBinding lib d then
          if stateCover : StateCover lib d batch.drivers.map then
            return ⟨shape,anchorLut,anchorCertificate,batch.drivers,batch.complete,ranks,covered,
              outputBinding,stateBinding,stateCover⟩
          else throw "physical-v66: a sequential formula has no physical driver"
        else throw "physical-v66: actual sequential formula does not match its anchor image"
      else throw "physical-v66: actual public outputs do not match their anchor images"
    else throw "physical-v66: image certificate has incomplete or cyclic coverage"

def check (lib : Library) (d : Design) : Except String Unit := do
  let _ ← checkFinal lib d

def Realizes (lib : Library) (d : Design) (values : Wire → Bool) : Prop :=
  ∀ inst ∈ d.mapped.comb.toList, values inst.output = cellValue lib inst values

def LeavesAgree (d : Design) (physicalValues sourceValues : Wire → Bool) : Prop :=
  ∀ wire, leafAt d.anchor.source wire = true →
    physicalValues wire = sourceValues (imageWire d wire)

/-- An accepted graph preserves the anchor value of every physically
available net for all input/current-state valuations. The induction uses
actual physical ranks, never numerical wire order. -/
theorem Certified.available_value_correct {lib : Library} {d : Design} (cert : Certified lib d)
    (physicalValues sourceValues : Wire → Bool)
    (physical : Realizes lib d physicalValues)
    (source : DagProofs.Realizes d.anchor.source.nodes sourceValues)
    (leaves : LeavesAgree d physicalValues sourceValues)
    (wire : Wire) (available : Available d cert.drivers.map wire) :
    physicalValues wire = sourceValues (imageWire d wire) := by
  have general : ∀ n, ∀ actual, rankOf cert.ranks actual = n →
      Available d cert.drivers.map actual →
      physicalValues actual = sourceValues (imageWire d actual) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro actual rank available
      cases leaf : leafAt d.anchor.source actual with
      | true => exact leaves actual leaf
      | false =>
        cases driver : cert.drivers.map[actual]? with
        | none => simp [Available,leaf,driver] at available
        | some inst =>
          obtain ⟨member,output,correct⟩ := cert.drivers.valid actual inst driver
          have agreement : ∀ pin ∈ inst.inputs.toList,
              physicalValues pin = sourceValues (imageWire d pin) := by
            intro pin hp
            have facts := cert.covered.1 inst member pin hp
            have smaller : rankOf cert.ranks pin < n := by simpa only [output,rank] using facts.1
            exact ih (rankOf cert.ranks pin) smaller pin rfl facts.2
          calc
            physicalValues actual = physicalValues inst.output := congrArg physicalValues output.symm
            _ = cellValue lib inst physicalValues := physical inst member
            _ = sourceValues (imageWire d inst.output) := correct sourceValues physicalValues source agreement
            _ = sourceValues (imageWire d actual) := congrArg (fun w => sourceValues (imageWire d w)) output
  exact general (rankOf cert.ranks wire) wire rfl available

theorem Certified.root_value_correct {lib : Library} {d : Design} (cert : Certified lib d)
    (physicalValues sourceValues : Wire → Bool) (physical : Realizes lib d physicalValues)
    (source : DagProofs.Realizes d.anchor.source.nodes sourceValues)
    (leaves : LeavesAgree d physicalValues sourceValues)
    (wire : Wire) (root : wire ∈ physicalRoots d) :
    physicalValues wire = sourceValues (imageWire d wire) :=
  cert.available_value_correct physicalValues sourceValues physical source leaves wire (cert.covered.2 wire root)

/-- Nonvacuity: every source realization induces a physical realization of
the accepted cells through the checked semantic image. -/
theorem Certified.image_realizes {lib : Library} {d : Design} (cert : Certified lib d)
    (sourceValues : Wire → Bool) (source : DagProofs.Realizes d.anchor.source.nodes sourceValues) :
    Realizes lib d (fun wire => sourceValues (imageWire d wire)) := by
  intro inst member
  exact (cert.complete inst member sourceValues (fun wire => sourceValues (imageWire d wire))
    source (fun _ _ => rfl)).symm

def outputValues (ports : Array Backend.Port) (values : Wire → Bool) : List (String × List Bool) :=
  ports.toList.map fun port => (port.name,port.bus.bits.toList.map values)

/-- The actual public bit ordering and port names are tied to the anchor by a
checked dependent equality, in addition to the physical wire-image theorem. -/
theorem Certified.outputs_correct {lib : Library} {d : Design} (cert : Certified lib d)
    (physicalValues sourceValues : Wire → Bool) (physical : Realizes lib d physicalValues)
    (source : DagProofs.Realizes d.anchor.source.nodes sourceValues)
    (leaves : LeavesAgree d physicalValues sourceValues) :
    outputValues d.mapped.source.outputs physicalValues = outputValues d.anchor.source.outputs sourceValues := by
  have pointwise : outputValues d.mapped.source.outputs physicalValues =
      outputValues d.mapped.source.outputs (fun wire => sourceValues (imageWire d wire)) := by
    apply List.map_congr_left
    intro port member
    congr 1
    apply List.map_congr_left
    intro wire bit
    apply cert.root_value_correct physicalValues sourceValues physical source leaves wire
    exact List.mem_append_left _ (Lut6Proofs.output_root d.mapped.source port member wire bit)
  have bindings := congrArg
    (fun rows : List (String × List Wire) => rows.map fun row => (row.1,row.2.map sourceValues)) cert.outputBinding
  simp only [OutputBinding,outputImages,List.map_map,Function.comp_def,List.map_id_fun] at bindings
  exact pointwise.trans bindings

theorem StateFormula.value_congr (formula : StateFormula) (left right : Wire → Bool) (edge : Bool)
    (agree : ∀ wire ∈ formula.roots, left wire = right wire) :
    formula.value left edge = formula.value right edge := by
  have q := agree formula.q (by simp [StateFormula.roots])
  have data := agree formula.d (by simp [StateFormula.roots])
  cases control : formula.control with
  | none => simp [StateFormula.value,control,q,data]
  | some entry =>
    obtain ⟨wire,high,value⟩ := entry
    have reset := agree wire (by simp [StateFormula.roots,control])
    simp [StateFormula.value,control,q,data,reset]

theorem StateFormula.value_mapWires (formula : StateFormula) (image : Wire → Wire)
    (values : Wire → Bool) (edge : Bool) :
    (formula.mapWires image).value values edge = formula.value (fun wire => values (image wire)) edge := by
  cases control : formula.control with
  | none => simp [StateFormula.mapWires,StateFormula.value,control]
  | some entry =>
    obtain ⟨wire,high,value⟩ := entry
    simp [StateFormula.mapWires,StateFormula.value,control]

def eventValues (lib : Library) (mapped : MappedCircuit) (values : Wire → Bool) (edge : Bool) : List Bool :=
  (stateFormulas lib mapped).map fun formula => formula.value values edge

/-- Every physical FF update, including async clear/preset and non-edge hold,
agrees for arbitrary current states. This is the project's binary event model;
it is not an assertion about four-state/delta-cycle RTL scheduling. -/
theorem Certified.events_correct {lib : Library} {d : Design} (cert : Certified lib d)
    (physicalValues sourceValues : Wire → Bool) (physical : Realizes lib d physicalValues)
    (source : DagProofs.Realizes d.anchor.source.nodes sourceValues)
    (leaves : LeavesAgree d physicalValues sourceValues) (edge : Bool) :
    eventValues lib d.mapped physicalValues edge = eventValues lib d.anchor sourceValues edge := by
  have pointwise : eventValues lib d.mapped physicalValues edge =
      (stateFormulas lib d.mapped).map (fun formula =>
        (formula.mapWires (imageWire d)).value sourceValues edge) := by
    apply List.map_congr_left
    intro formula member
    rw [StateFormula.value_mapWires]
    apply StateFormula.value_congr
    intro wire root
    exact cert.available_value_correct physicalValues sourceValues physical source leaves wire
      (cert.stateCover formula member wire root)
  have bindings := congrArg
    (fun rows : List StateFormula => rows.map fun formula => formula.value sourceValues edge) cert.stateBinding
  simp only [StateBinding,List.map_map,Function.comp_def] at bindings
  exact pointwise.trans bindings

def checkText (lib : Library) (d : Design) (text : String) : Except String Unit :=
  NativeMappingV65.checkText lib d.mapped text

private def identifier (name : String) : String :=
  let firstOkay := name.toList.head?.any (fun c => c.isAlpha || c == '_' || c == '$')
  if firstOkay && name.toList.all (fun c => c.isAlphanum || c == '_' || c == '$') then name
  else "\\" ++ name ++ " "

private def plainIdentifier (name : String) : Bool :=
  name.toList.head?.any (fun c => c.isAlpha || c == '_' || c == '$') &&
    name.toList.all (fun c => c.isAlphanum || c == '_' || c == '$')

/-- The emitted netlist uses actual physical pins and stable wire names. Its
bytes are parsed again and compared against the admitted final physical graph,
including all FF pins. Original reference NAND bytes need not be regenerated. -/
def verilog (lib : Library) (d : Design) : Except String String := do
  let _ ← checkFinal lib d
  let mapped := d.mapped
  let source := mapped.source
  if !plainIdentifier source.name ||
      !(source.inputs++source.outputs).all (fun p => plainIdentifier p.name) then
    throw "physical-v66: text readback requires plain top-level identifiers"
  let names := if source.portOrder.isEmpty then (source.inputs++source.outputs).map (·.name)
    else source.portOrder
  let wireBase := Lut6Emission.wirePrefix source
  let wire := fun id : Nat => wireBase ++ toString id
  let mut text := "// LeanSynth 0.69.0: checked physical cell image\n" ++
    s!"module {identifier source.name}({String.intercalate ", " (names.toList.map identifier)});\n"
  for port in source.inputs do
    text := text ++ s!"  input [{port.bus.width-1}:0] {identifier port.name};\n"
  for port in source.outputs do
    text := text ++ s!"  output [{port.bus.width-1}:0] {identifier port.name};\n"
  let driven := mapped.comb.foldl (fun set inst => set.insert inst.output) ({} : Std.HashSet Wire)
  for i in [:source.nodes.size] do
    match source.nodes[i]! with
    | .const value => text := text ++ s!"  wire {wire i};\n  assign {wire i} = 1'b{if value then 1 else 0};\n"
    | .input name bit => text := text ++ s!"  wire {wire i};\n  assign {wire i} = {identifier name}[{bit}];\n"
    | .state _ _ => text := text ++ s!"  wire {wire i};\n"
    | .nand _ _ => if driven.contains i then text := text ++ s!"  wire {wire i};\n"
  for inst in mapped.comb do
    let cell := lib.cells[inst.cell]!
    let mut pins := #[s!".{identifier cell.output}({wire inst.output})"]
    for pin in [:cell.inputs.size] do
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
            else throw "physical-v66: unsupported sequential input pin"
          | _,_ => throw "physical-v66: unsupported sequential input pin"
      pins := pins.push s!".{identifier pin.name}({wire value})"
    text := text ++ s!"  {identifier cell.name} {wireBase}ff{inst.sourceIndex} ({String.intercalate ", " pins.toList});\n"
  for port in source.outputs do
    for bit in [:port.bus.width] do
      text := text ++ s!"  assign {identifier port.name}[{bit}] = {wire port.bus.bits[bit]!};\n"
  let finalText := text ++ "endmodule\n"
  checkText lib d finalText
  return finalText

def Certified.toJson {lib : Library} {d : Design} (_cert : Certified lib d) : Lean.Json :=
  Lean.Json.mkObj [
    ("schema",Lean.toJson "leaneda.physical-image-certificate.v66"),
    ("anchor_nodes",Lean.toJson d.anchor.source.nodes.size),
    ("physical_wire_capacity",Lean.toJson d.mapped.source.nodes.size),
    ("checked_physical_cells",Lean.toJson d.mapped.comb.size),
    ("checked_state_bindings",Lean.toJson d.mapped.flops.size),
    ("stable_wire_ids",Lean.toJson true),
    ("physical_input_order_checked",Lean.toJson true),
    ("physical_pin_truth_substitution_proved",Lean.toJson true),
    ("all_valuation_local_image_certificates",Lean.toJson true),
    ("global_physical_rank_induction",Lean.toJson true),
    ("typed_output_image_equality",Lean.toJson true),
    ("typed_physical_ff_event_equality",Lean.toJson true),
    ("proof_type",Lean.toJson "NativePhysicalV66.Certified library design"),
    ("semantic_scope",Lean.toJson "All binary primary-input/current-state valuations; actual parsed Liberty Boolean functions and physical pins; FF binding and emitted-byte structure checked independently")]

end LeanEDA.NativePhysicalV66

