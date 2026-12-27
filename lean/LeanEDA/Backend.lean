import LeanEDA.Logic
import LeanEDA.BitPrograms
import Std

namespace LeanEDA.Backend

abbrev Wire := Nat
/-- A bus carries its width in a standard dependent Vector; bit 0 is the LSB. -/
structure Bus where
  width : Nat
  data : Vector Wire width
  deriving Repr

def Bus.ofArray (a : Array Wire) : Bus := ⟨a.size, a.toVector⟩
def Bus.bits (b : Bus) : Array Wire := b.data.toArray
def Bus.get (b : Bus) (i : Fin b.width) : Wire := b.data[i]
def Bus.value (b : Bus) (env : Wire → Bool) : BitVec b.width :=
  BitVec.ofNat b.width (LeanEDA.bitsValue (b.bits.toList.map env))
instance : Inhabited Bus := ⟨Bus.ofArray #[]⟩

inductive Node where
  | const : Bool → Node
  | input : String → Nat → Node
  | state : String → Nat → Node
  | nand : Wire → Wire → Node
  deriving Repr, Inhabited
structure Port where
  name : String
  bus : Bus
  deriving Repr, Inhabited
structure DFF where
  q : Wire
  d : Wire
  clock : Wire
  asyncReset : Option (Wire × Bool × Bool) := none
  deriving Repr, Inhabited
structure Circuit where
  name : String := "top"
  portOrder : Array String := #[]
  nodes : Array Node := #[.const false, .const true]
  inputs : Array Port := #[]
  outputs : Array Port := #[]
  flops : Array DFF := #[]
  initialValues : Array (Wire × Bool) := #[]
  deriving Repr, Inhabited
structure Builder where
  circuit : Circuit := {}
  sharing : Std.HashMap (Wire × Wire) Wire := {}
  deriving Inhabited
abbrev Build := StateT Builder (Except String)

/-- Retained v0.24 helper body for the universal executable-equality audit. -/
private def freshReference (n : Node) : Build Wire := do
  let b ← get
  let i := b.circuit.nodes.size
  if i >= 1000000 then throw "netlist node budget (1000000) exceeded"
  set {b with circuit := {b.circuit with nodes := b.circuit.nodes.push n}}
  return i

/-- Explicit ownership of the input state lets the native runtime release the
old builder before appending. The observable state transition is unchanged. -/
def fresh (n : Node) : Build Wire := fun b =>
  let i := b.circuit.nodes.size
  if i >= 1000000 then .error "netlist node budget (1000000) exceeded"
  else .ok (i,{b with circuit := {b.circuit with nodes := b.circuit.nodes.push n}})

theorem fresh_reference_eq (n : Node) : fresh n = freshReference n := by
  funext b
  simp [fresh, freshReference, StateT.bind, StateT.pure, StateT.get, StateT.set,
    StateT.lift, MonadStateOf.get, MonadStateOf.set, Bind.bind, Pure.pure,
    Except.bind, Except.pure, get, set, getThe, throw, throwThe, MonadExceptOf.throw]
  split <;> rfl

def nand (a b : Wire) : Build Wire := do
  let key := (min a b, max a b)
  if let some w := (← get).sharing[key]? then return w
  let w ← fresh (.nand key.1 key.2)
  modify fun s => {s with sharing := s.sharing.insert key w}
  return w

def emitTree : LeanEDA.Nand → Build Wire
  | .zero => pure 0
  | .one => pure 1
  | .var i => pure i
  | .gate a b => do nand (← emitTree a) (← emitTree b)

def atom (w : Wire) : LeanEDA.Expr :=
  if w == 0 then .zero else if w == 1 then .one else .var w

/-- The executable synthesis path uses the proved Boolean compiler, not a duplicate. -/
def gate (e : LeanEDA.Expr) : Build Wire := emitTree (LeanEDA.compile e)
def inv (a : Wire) : Build Wire := gate (.neg (atom a))
def and2 (a b : Wire) : Build Wire := gate (.conj (atom a) (atom b))
def or2 (a b : Wire) : Build Wire := gate (.disj (atom a) (atom b))
def xor2 (a b : Wire) : Build Wire := gate (.xor (atom a) (atom b))
def mux (s a b : Wire) : Build Wire := gate (.mux (atom s) (atom a) (atom b))

/-- Production bit cells used by the shared, proved word programs. -/
def wordFullAdder (a b carry : Wire) : Build (Wire × Wire) := do
  let sum ← gate (BitPrograms.sumTemplate (atom a) (atom b) (atom carry))
  let next ← gate (BitPrograms.carryTemplate (atom a) (atom b) (atom carry))
  return (sum,next)

def wordLessStep (a b previous : Wire) : Build Wire :=
  gate (BitPrograms.lessTemplate (atom a) (atom b) (atom previous))

def wordOps : BitPrograms.Ops Build Wire :=
  {fullAdder := wordFullAdder, lessStep := wordLessStep, mux := mux}

def literal (width value : Nat) : Bus :=
  let v := BitVec.ofNat width value
  Bus.ofArray ((Array.range width).map (fun i => if v.getLsbD i then 1 else 0))
def resize (a : Bus) (w : Nat) : Bus :=
  Bus.ofArray ((Array.range w).map (fun i => a.bits[i]?.getD 0))
def unary (f : Wire → Build Wire) (a : Bus) : Build Bus := do
  return Bus.ofArray (← a.bits.mapM f)
def binary (f : Wire → Wire → Build Wire) (a b : Bus) : Build Bus := do
  let w := max a.width b.width
  let a := resize a w; let b := resize b w
  return Bus.ofArray (← (Array.range w).mapM (fun i => f a.bits[i]! b.bits[i]!))
def anyBit (a : Bus) : Build Wire := a.bits.foldlM or2 0

def add (a b : Bus) (cin : Wire := 0) : Build Bus := do
  let w := max a.width b.width
  let a := resize a w; let b := resize b w
  let out ← BitPrograms.rippleM wordOps a.bits.toList b.bits.toList cin
  return Bus.ofArray out.1.toArray

def sub (a b : Bus) : Build Bus := do
  let w := max a.width b.width
  add (resize a w) (← unary inv (resize b w)) 1

def multiply (a b : Bus) : Build Bus := do
  let w := max a.width b.width
  let a := resize a w; let b := resize b w
  let mut out := literal w 0
  for k in [0:w] do
    let mut term := Array.replicate w 0
    for j in [k:w] do term := term.set! j (← and2 a.bits[j-k]! b.bits[k]!)
    out ← add out (Bus.ofArray term)
  return out

def equal (a b : Bus) : Build Wire := do inv (← anyBit (← binary xor2 a b))
def less (a b : Bus) : Build Wire := do
  let w := max a.width b.width
  let a := resize a w; let b := resize b w
  BitPrograms.lessM wordOps a.bits.toList b.bits.toList 0

def select (s : Wire) (a b : Bus) : Build Bus := do
  let w := max a.width b.width
  let a := resize a w; let b := resize b w
  return Bus.ofArray (← BitPrograms.selectM wordOps s a.bits.toList b.bits.toList).toArray

def shift (a b : Bus) (left : Bool) : Build Bus := do
  let mut out := a
  for k in [0:b.width] do
    let amount := 2^k
    let moved := Bus.ofArray ((Array.range a.width).map fun i =>
      if left then if i < amount then 0 else out.bits[i-amount]?.getD 0
      else out.bits[i+amount]?.getD 0)
    out ← select b.bits[k]! moved out
  return out

/-- Mark a wire without changing the mask length. Out-of-range raw roots are ignored. -/
def markLive (live : Array Bool) (wire : Nat) : Array Bool := live.set! wire true

/-- All observable roots: outputs, state update/control wires and explicit initial values. -/
def liveRoots (c : Circuit) : List Wire :=
  c.outputs.toList.flatMap (fun p => p.bus.bits.toList) ++
  c.flops.toList.flatMap (fun f =>
    [f.q,f.d,f.clock] ++ (match f.asyncReset with
      | none => []
      | some (r,_,_) => [r])) ++
  c.initialValues.toList.map Prod.fst

def markDependencies (nodes : Array Node) (i : Nat) (live : Array Bool) : Array Bool :=
  if live[i]?.getD false then
    match nodes[i]? with
    | some (.nand a b) => markLive (markLive live a) b
    | _ => live
  else live

/-- Descending propagation follows the original topological node numbering. -/
def propagateLive (nodes : Array Node) : Nat → Array Bool → Array Bool
  | 0, live => live
  | n+1, live => propagateLive nodes n (markDependencies nodes n live)

/-- Keep ports and all flops; only unreachable combinational gates are dropped. -/
def liveNodes (c : Circuit) : Array Bool :=
  propagateLive c.nodes c.nodes.size
    ((liveRoots c).foldl markLive (Array.replicate c.nodes.size false))

def check (c : Circuit) : Except String Unit := do
  if c.nodes.size < 2 then throw "netlist is missing constant wires"
  match c.nodes[0]!, c.nodes[1]! with
  | .const false, .const true => pure ()
  | _, _ => throw "constant wires 0/1 have invalid values"
  let mut portNames : Std.HashSet String := {}
  for p in c.inputs ++ c.outputs do
    if portNames.contains p.name then throw s!"duplicate top-level port '{p.name}'"
    portNames := portNames.insert p.name
  for p in c.inputs do
    for bit in [0:p.bus.width] do
      let w := p.bus.bits[bit]!
      if w >= c.nodes.size then throw "out-of-range primary input"
      match c.nodes[w]! with
      | .input name k => if name != p.name || k != bit then throw "primary input identity mismatch"
      | _ => throw "primary input refers to non-input node"
  if !c.portOrder.isEmpty then
    if c.portOrder.size != portNames.size then throw "top-level port ordering has the wrong size"
    let mut ordered : Std.HashSet String := {}
    for name in c.portOrder do
      if !portNames.contains name || ordered.contains name then throw "invalid top-level port ordering"
      ordered := ordered.insert name
  let mut stateDrivers : Std.HashSet Wire := {}
  for i in [0:c.nodes.size] do
    if let .nand a b := c.nodes[i]! then
      if a >= i || b >= i then throw s!"non-topological NAND at {i}"
  for p in c.inputs ++ c.outputs do
    for w in p.bus.bits do if w >= c.nodes.size then throw "out-of-range port reference"
  for f in c.flops do
    if stateDrivers.contains f.q then throw "multiple DFF drivers for one state wire"
    stateDrivers := stateDrivers.insert f.q
    if f.q >= c.nodes.size || f.d >= c.nodes.size || f.clock >= c.nodes.size then
      throw "out-of-range DFF reference"
    if let .state _ _ := c.nodes[f.q]! then pure () else throw "DFF output is not a state wire"
    if let .input _ _ := c.nodes[f.clock]! then pure () else throw "gated/internal clocks are unsupported"
    if let some (r,_,_) := f.asyncReset then
      if r >= c.nodes.size then throw "invalid asynchronous reset reference"
      if let .input _ _ := c.nodes[r]! then pure () else throw "asynchronous reset must be a primary input"
  for i in [0:c.nodes.size] do
    if let .state _ _ := c.nodes[i]! then
      if !stateDrivers.contains i then throw "state wire has no next-state driver"

/-- Pure cycle-step evaluator. Initial state is supplied, never silently assumed zero. -/
def evaluate (c : Circuit) (inputs states : Array Bool) : Array Bool := Id.run do
  let mut vs := #[]
  let mut ip := 0; let mut sp := 0
  for node in c.nodes do
    let v := match node with
      | .const b => b
      | .input _ _ => let b := inputs[ip]?.getD false; b
      | .state _ _ => let b := states[sp]?.getD false; b
      | .nand a b => !(vs[a]?.getD false && vs[b]?.getD false)
    if let .input _ _ := node then ip := ip + 1
    if let .state _ _ := node then sp := sp + 1
    vs := vs.push v
  return vs

def verilog (c : Circuit) : String := Id.run do
  let live := liveNodes c
  let names := if c.portOrder.isEmpty then (c.inputs ++ c.outputs).toList.map (·.name) else c.portOrder.toList
  let mut wirePrefix := "__leaneda_w"
  for _ in [0:((names.map String.length).foldl max 0)+1] do
    if names.any (fun name => name.startsWith wirePrefix) then wirePrefix := wirePrefix ++ "_"
  let mut s := s!"// Generated by LeanEDA 0.36.0 (NAND2 + posedge DFF)\nmodule {c.name}({String.intercalate ", " names});\n"
  for p in c.inputs do s := s ++ s!"  input [{p.bus.width-1}:0] {p.name};\n"
  for p in c.outputs do s := s ++ s!"  output [{p.bus.width-1}:0] {p.name};\n"
  for i in [0:c.nodes.size] do
    let n := c.nodes[i]!
    if live[i]! || (match n with | .input _ _ => true | _ => false) then
      let kind := match n with | .state _ _ => "reg" | _ => "wire"
      s := s ++ s!"  {kind} {wirePrefix}{i};\n"
      match n with
      | .const b => s := s ++ s!"  assign {wirePrefix}{i} = 1'b{if b then 1 else 0};\n"
      | .input name bit => s := s ++ s!"  assign {wirePrefix}{i} = {name}[{bit}];\n"
      | .state _ _ => pure ()
      | .nand a b => s := s ++ s!"  assign {wirePrefix}{i} = ~({wirePrefix}{a} & {wirePrefix}{b});\n"
  for f in c.flops do
    match f.asyncReset with
    | none => s := s ++ s!"  always @(posedge {wirePrefix}{f.clock}) {wirePrefix}{f.q} <= {wirePrefix}{f.d};\n"
    | some (r, high, value) =>
      let edge := if high then "posedge" else "negedge"
      let cond := if high then s!"{wirePrefix}{r}" else s!"!{wirePrefix}{r}"
      s := s ++ s!"  always @(posedge {wirePrefix}{f.clock} or {edge} {wirePrefix}{r}) if ({cond}) {wirePrefix}{f.q} <= 1'b{if value then 1 else 0}; else {wirePrefix}{f.q} <= {wirePrefix}{f.d};\n"
  for (q,v) in c.initialValues do s := s ++ s!"  initial {wirePrefix}{q} = 1'b{if v then 1 else 0};\n"
  for p in c.outputs do
    for i in [0:p.bus.width] do s := s ++ s!"  assign {p.name}[{i}] = {wirePrefix}{p.bus.bits[i]!};\n"
  return s ++ "endmodule\n"

def statistics (c : Circuit) : Lean.Json := Id.run do
  let live := liveNodes c
  let mut gates := 0; let mut levels := Array.replicate c.nodes.size 0
  let mut depth := 0
  for i in [0:c.nodes.size] do
    if live[i]! then
      if let .nand a b := c.nodes[i]! then
        gates := gates+1
        let d := 1 + max levels[a]! levels[b]!
        levels := levels.set! i d
        depth := max depth d
  return Lean.Json.mkObj [
    ("top", Lean.toJson c.name), ("nand2", Lean.toJson gates), ("dff", Lean.toJson c.flops.size),
    ("logic_depth", Lean.toJson depth), ("allocated_nodes", Lean.toJson c.nodes.size),
    ("input_bits", Lean.toJson ((c.inputs.toList.map (·.bus.width)).sum)),
    ("output_bits", Lean.toJson ((c.outputs.toList.map (·.bus.width)).sum))]

end LeanEDA.Backend
