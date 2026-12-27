import LeanEDA.Backend

/-! A six-input lookup-table target that retains the original interface and
state identifiers. A cell's input zero is the least-significant truth-table
address bit. The mapped evaluator reads only input/state leaves and LUT INIT
bits; it does not evaluate source NANDs. -/
namespace LeanEDA.Lut6
open Backend

structure Cell where
  output : Wire
  inputs : Array Wire
  init : BitVec 64
  deriving Repr, Inhabited, BEq, DecidableEq

structure Circuit where
  source : Backend.Circuit
  cells : Array Cell
  deriving Repr, Inhabited

def Cell.index (cell : Cell) (values : Wire → Bool) : Nat :=
  LeanEDA.bitsValue (cell.inputs.toList.map values)

def Cell.value (cell : Cell) (values : Wire → Bool) : Bool :=
  cell.init.getLsbD (cell.index values)

/-- Each pin's pattern across all 64 rows. Dimensions not used by a cell are
still present, so a smaller cell's INIT repeats across unused pin settings. -/
def variableTable (slot : Nat) : BitVec 64 :=
  (BitVec.ofBoolListLE ((List.range 64).map (fun row => row.testBit slot))).setWidth 64

def constantTable (value : Bool) : BitVec 64 := if value then -1 else 0

def arrayValues (values : Array Bool) : Wire → Bool := fun wire => values[wire]?.getD false

abbrev LeafState := Nat × Nat × Array Bool

def leafStep (inputs states : Array Bool) (state : LeafState) (node : Node) : LeafState :=
  match node with
  | .const value => (state.1,state.2.1,state.2.2.push value)
  | .input _ _ => (state.1+1,state.2.1,state.2.2.push (inputs[state.1]?.getD false))
  | .state _ _ => (state.1,state.2.1+1,state.2.2.push (states[state.2.1]?.getD false))
  | .nand _ _ => (state.1,state.2.1,state.2.2.push false)

def initializeLeaves (source : Backend.Circuit) (inputs states : Array Bool) : Array Bool :=
  (source.nodes.toList.foldl (leafStep inputs states) (0,0,#[])).2.2

def cellStep (values : Array Bool) (cell : Cell) : Array Bool :=
  values.set! cell.output (cell.value (arrayValues values))

def evaluate (circuit : Circuit) (inputs states : Array Bool) : Array Bool :=
  circuit.cells.toList.foldl cellStep (initializeLeaves circuit.source inputs states)

def outputValues (circuit : Circuit) (inputs states : Array Bool) : List (String × Nat × Nat) :=
  let values := arrayValues (evaluate circuit inputs states)
  circuit.source.outputs.toList.map fun port =>
    (port.name,port.bus.width,(port.bus.value values).toNat)

/-- The explicit event abstraction used by the mapped target. Asynchronous
reset wins; otherwise an edge loads d and a non-edge holds q. -/
def eventValues (circuit : Circuit) (inputs states : Array Bool) (positiveEdge : Bool) : Array Bool :=
  let values := arrayValues (evaluate circuit inputs states)
  circuit.source.flops.map fun flop =>
    let ordinary := if positiveEdge then values flop.d else values flop.q
    match flop.asyncReset with
    | none => ordinary
    | some (wire,high,value) => if values wire == high then value else ordinary

def nextValues (circuit : Circuit) (inputs states : Array Bool) : Array Bool :=
  eventValues circuit inputs states true

def isLeaf : Node → Bool
  | .nand _ _ => false
  | _ => true

/-- Structural target checks are independent of cut selection. Semantic
checking of INIT against source cones is a separate certificate-producing gate. -/
def check (circuit : Circuit) : Except String Unit := do
  Backend.check circuit.source
  let mut available := circuit.source.nodes.map isLeaf
  let mut previous : Option Wire := none
  for cell in circuit.cells do
    if cell.inputs.size > 6 then throw "lut6: cell has more than six inputs"
    if cell.output >= circuit.source.nodes.size then throw "lut6: cell output is out of range"
    match circuit.source.nodes[cell.output]! with
    | .nand _ _ => pure ()
    | _ => throw "lut6: cell output must replace a source NAND"
    if let some earlier := previous then
      if cell.output <= earlier then throw "lut6: cell outputs must be strictly increasing"
    previous := some cell.output
    let mut used : Std.HashSet Wire := {}
    for pin in cell.inputs do
      if pin >= cell.output then throw "lut6: cell input is not before its output"
      if !(available[pin]?.getD false) then throw "lut6: cell input has no mapped driver"
      if used.contains pin then throw "lut6: duplicate cell input"
      used := used.insert pin
    available := available.set! cell.output true
  for root in Backend.liveRoots circuit.source do
    if !(available[root]?.getD false) then throw "lut6: observable root has no mapped driver"
  for (wire,_) in circuit.source.initialValues do
    match circuit.source.nodes[wire]? with
    | some (.state _ _) => pure ()
    | _ => throw "lut6: initial value does not target a state bit"

def statistics (circuit : Circuit) : Lean.Json := Id.run do
  let mut depths := Array.replicate circuit.source.nodes.size 0
  let mut depth := 0
  let mut histogram := Array.replicate 7 0
  let mut maxInputs := 0
  for cell in circuit.cells do
    let level := 1 + cell.inputs.foldl (fun old wire => max old (depths[wire]?.getD 0)) 0
    depths := depths.set! cell.output level
    depth := max depth level
    maxInputs := max maxInputs cell.inputs.size
    histogram := histogram.set! cell.inputs.size ((histogram[cell.inputs.size]?.getD 0)+1)
  let live := Backend.liveNodes circuit.source
  let mut sourceGates := 0
  for wire in [0:circuit.source.nodes.size] do
    if live[wire]?.getD false then
      if let .nand _ _ := circuit.source.nodes[wire]! then sourceGates := sourceGates+1
  return Lean.Json.mkObj [
    ("target",Lean.toJson "lut6"),
    ("top",Lean.toJson circuit.source.name),
    ("lut6",Lean.toJson circuit.cells.size),
    ("lut_depth",Lean.toJson depth),
    ("max_lut_inputs",Lean.toJson maxInputs),
    ("lut_inputs_histogram",Lean.toJson histogram),
    ("constant_cells",Lean.toJson (histogram[0]?.getD 0)),
    ("flops",Lean.toJson circuit.source.flops.size),
    ("dff",Lean.toJson circuit.source.flops.size),
    ("source_nand2",Lean.toJson sourceGates),
    ("source_allocated_nodes",Lean.toJson circuit.source.nodes.size),
    ("input_bits",Lean.toJson ((circuit.source.inputs.toList.map (·.bus.width)).sum)),
    ("output_bits",Lean.toJson ((circuit.source.outputs.toList.map (·.bus.width)).sum))]

end LeanEDA.Lut6
