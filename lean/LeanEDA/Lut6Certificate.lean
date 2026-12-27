import LeanEDA.Lut6Tables

/-! A certificate-producing LUT6 gate, independent of cut selection. A bounded
postorder proposes source cones; a proved table interpreter recomputes their
truth functions. Coverage and decreasing cut boundaries are checked separately.
The optimizer's quality choices are not correctness assumptions. -/
namespace LeanEDA.Lut6Certificate
open Backend Lut6Tables

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- This discovery procedure is untrusted: the subsequent table checker must
accept its proposed order. A work counter bounds every popped traversal item. -/
def discover (nodes : Array Node) (pins : List Wire) : Nat → List (Wire × Bool) →
    Std.HashSet Wire → List Wire → Except String (Nat × List Wire)
  | fuel, [], _, order => .ok (fuel,order.reverse)
  | 0, _ :: _, _, _ => .error "lut6 certificate: cone work budget exceeded"
  | fuel+1, (wire,ready) :: rest, done, order =>
    if done.contains wire then discover nodes pins fuel rest done order
    else if ready || pins.contains wire then
      discover nodes pins fuel rest (done.insert wire) (wire :: order)
    else match nodes[wire]? with
    | some (.const _) => discover nodes pins fuel rest (done.insert wire) (wire :: order)
    | some (.nand left right) =>
      if left < wire && right < wire then
        discover nodes pins fuel ((left,false) :: (right,false) :: (wire,true) :: rest) done order
      else .error "lut6 certificate: non-topological source cone"
    | some (.input ..) | some (.state ..) => .error "lut6 certificate: cut misses a source leaf"
    | none => .error "lut6 certificate: source wire is out of range"

/-- Every accepted cell carries a proved all-valuation source-cone equality. -/
def certifyCell (nodes : Array Node) (cell : Lut6.Cell) (fuel : Nat) :
    Except String (CertifiedTable nodes cell.inputs.toList cell.output cell.init × Nat) := do
  if width : cell.inputs.toList.length ≤ 6 then
    let (remaining,trace) ← discover nodes cell.inputs.toList fuel [(cell.output,false)] {} []
    match checked : computeTrace nodes cell.inputs.toList trace {} with
    | none => throw "lut6 certificate: invalid source-cone order"
    | some cache =>
      if root : cache[cell.output]? = some cell.init then
        return (⟨width,trace,cache,checked,root⟩,remaining)
      else throw "lut6 certificate: INIT does not match the source cone"
  else throw "lut6 certificate: more than six cut inputs"

abbrev Drivers := Std.HashMap Wire Lut6.Cell

structure CheckedDrivers (nodes : Array Node) (cells : List Lut6.Cell) where
  map : Drivers
  valid : ∀ wire cell, map[wire]? = some cell →
    cell ∈ cells ∧ cell.output = wire ∧
      TableCorrect nodes cell.inputs.toList cell.output cell.init

def CheckedDrivers.empty (nodes : Array Node) (cells : List Lut6.Cell) :
    CheckedDrivers nodes cells :=
  ⟨{},by intro wire cell lookup; simp at lookup⟩

def CheckedDrivers.insert {nodes : Array Node} {cells : List Lut6.Cell}
    (drivers : CheckedDrivers nodes cells) (cell : Lut6.Cell)
    (member : cell ∈ cells)
    (correct : TableCorrect nodes cell.inputs.toList cell.output cell.init) :
    CheckedDrivers nodes cells :=
  ⟨drivers.map.insert cell.output cell,by
    intro wire actual lookup
    rw [Std.HashMap.getElem?_insert] at lookup
    split at lookup
    · next same =>
      have same : cell.output = wire := eq_of_beq same
      cases lookup
      exact ⟨member,same,correct⟩
    · exact drivers.valid wire actual lookup⟩

structure CheckedBatch (nodes : Array Node) (cells todo : List Lut6.Cell) where
  drivers : CheckedDrivers nodes cells
  complete : ∀ cell ∈ todo, TableCorrect nodes cell.inputs.toList cell.output cell.init

/-- The result goal stays fixed while `todo` shrinks. All established semantic
facts travel in an erased proof accumulator, so the executable recursive call
is in tail position even for covers with tens of thousands of cells. -/
def certifyCellsLoop (nodes : Array Node) (cells goal : List Lut6.Cell) :
    (todo : List Lut6.Cell) → (∀ cell ∈ todo, cell ∈ cells) →
    CheckedDrivers nodes cells →
    (∀ cell ∈ goal, cell ∉ todo → TableCorrect nodes cell.inputs.toList cell.output cell.init) →
    Nat → Except String (CheckedBatch nodes cells goal × Nat)
  | [], _, drivers, prior, fuel => .ok (⟨drivers,fun cell member => prior cell member (by simp)⟩,fuel)
  | cell :: rest, members, drivers, prior, fuel => do
    let (certificate,remaining) ← certifyCell nodes cell fuel
    let next := drivers.insert cell (members cell (by simp)) certificate.correct
    certifyCellsLoop nodes cells goal rest
      (fun later member => members later (List.mem_cons_of_mem _ member))
      next (by
        intro actual member absent
        by_cases same : actual = cell
        · subst actual; exact certificate.correct
        · exact prior actual member (by simpa only [List.mem_cons,not_or,same,false_or] using absent))
      remaining

def certifyCells (nodes : Array Node) (cells : List Lut6.Cell)
    (todo : List Lut6.Cell) (members : ∀ cell ∈ todo, cell ∈ cells)
    (drivers : CheckedDrivers nodes cells) (fuel : Nat) :
    Except String (CheckedBatch nodes cells todo × Nat) :=
  certifyCellsLoop nodes cells todo todo members drivers
    (fun _ member absent => False.elim (absent member)) fuel

/-- Constants, inputs and old-state bits are available directly. Every source
NAND used at a cut or an observable root must have a checked mapped driver. -/
def Available (source : Backend.Circuit) (drivers : Drivers) (wire : Wire) : Prop :=
  match source.nodes[wire]? with
  | none => False
  | some (.nand ..) => drivers[wire]?.isSome = true
  | _ => True

instance (source : Backend.Circuit) (drivers : Drivers) (wire : Wire) :
    Decidable (Available source drivers wire) := by
  unfold Available
  cases source.nodes[wire]? with
  | none => infer_instance
  | some node => cases node <;> infer_instance

def OrderedSource (source : Backend.Circuit) : Prop :=
  ∀ wire ∈ List.range source.nodes.size,
    match source.nodes[wire]? with
    | some (.nand left right) => left < wire ∧ right < wire
    | _ => True

instance (source : Backend.Circuit) : Decidable (OrderedSource source) := by
  letI : DecidablePred (fun wire : Wire =>
      match source.nodes[wire]? with
      | some (.nand left right) => left < wire ∧ right < wire
      | _ => True) := fun wire => by
    dsimp only
    cases source.nodes[wire]? with
    | none => infer_instance
    | some node => cases node <;> infer_instance
  unfold OrderedSource
  infer_instance

def Cover (circuit : Lut6.Circuit) (drivers : Drivers) : Prop :=
  OrderedSource circuit.source ∧
  (∀ cell ∈ circuit.cells.toList, cell.inputs.toList.length ≤ 6 ∧
    ∀ pin ∈ cell.inputs.toList, pin < cell.output ∧ Available circuit.source drivers pin) ∧
  ∀ root ∈ Backend.liveRoots circuit.source, Available circuit.source drivers root

instance (circuit : Lut6.Circuit) (drivers : Drivers) : Decidable (Cover circuit drivers) := by
  unfold Cover
  infer_instance

structure Certified (circuit : Lut6.Circuit) where
  checked : Lut6.check circuit = .ok ()
  drivers : CheckedDrivers circuit.source.nodes circuit.cells.toList
  complete : ∀ cell ∈ circuit.cells.toList,
    TableCorrect circuit.source.nodes cell.inputs.toList cell.output cell.init
  covered : Cover circuit drivers.map

/-- A real executable admission gate. Failed optimizer output is refused
before a caller can emit a mapped artifact. The default bounds cone discovery
work across the entire circuit, not separately for every LUT. -/
def certify (circuit : Lut6.Circuit) (workLimit : Nat := 20000000) :
    Except String (Certified circuit) :=
  match checked : Lut6.check circuit with
  | .error message => .error message
  | .ok () =>
    match certifyCells circuit.source.nodes circuit.cells.toList circuit.cells.toList
        (fun _ member => member) (CheckedDrivers.empty _ _) workLimit with
    | .error message => .error message
    | .ok (batch,_) =>
      if covered : Cover circuit batch.drivers.map then .ok ⟨checked,batch.drivers,batch.complete,covered⟩
      else .error "lut6 certificate: incomplete or non-topological cover"

theorem Certified.topological {circuit : Lut6.Circuit} (cert : Certified circuit) :
    DagProofs.Topological circuit.source.nodes := by
  intro wire left right lookup
  have bound := DagProofs.lookup_bound lookup
  have ordered := cert.covered.1 wire (List.mem_range.mpr bound)
  simpa only [lookup] using ordered

theorem Certified.root_available {circuit : Lut6.Circuit} (cert : Certified circuit)
    (wire : Wire) (member : wire ∈ Backend.liveRoots circuit.source) :
    Available circuit.source cert.drivers.map wire := cert.covered.2.2 wire member

theorem Certified.driver_correct {circuit : Lut6.Circuit} (cert : Certified circuit)
    (wire : Wire) (cell : Lut6.Cell) (lookup : cert.drivers.map[wire]? = some cell) :
    cell ∈ circuit.cells.toList ∧ cell.output = wire ∧
      TableCorrect circuit.source.nodes cell.inputs.toList cell.output cell.init :=
  cert.drivers.valid wire cell lookup

end LeanEDA.Lut6Certificate
