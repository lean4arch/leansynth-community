import LeanEDA.Elaborate
import LeanEDA.Backend
import LeanEDA.SourceSizing

/-! Independent source-state contracts and abstract simultaneous edge semantics. -/
namespace LeanEDA.SequentialSemantics
open Backend Elab SourceSizing

/-- Source meaning of clocked RHSs, without identifying next state with current
state. The width-indexed environment retains ordinary assignment sizing. -/
def ClockedModel (types : TypeEnv) (env next : ValueEnv)
    (equations : List Equation) : Prop :=
  ∀ equation ∈ equations, equation.clock.isSome = true →
    ∃ expr : SourceExpr, equation.rhs = expr.rtl ∧
      ∀ width, expr.assign types env width = next width equation.name

structure StateBitSpec where
  name : String
  width : Nat
  bit : Nat
  clock : String
  reset : Option (String × Bool × Nat)
  initial : Option Nat
  deriving Repr

def initialOf (declarations : Std.HashMap String Signal) (name : String) : Option Nat :=
  (declarations[name]?).bind Signal.init

def equationBits (types : TypeEnv) (declarations : Std.HashMap String Signal)
    (equation : Equation) : List StateBitSpec :=
  match equation.clock with
  | none => []
  | some clock => (List.range (types equation.name).width).map fun bit =>
      ⟨equation.name,(types equation.name).width,bit,clock,equation.asyncReset,
        initialOf declarations equation.name⟩

/-- Independent state-bit order: original clocked equation order, LSB first. -/
def stateBits (types : TypeEnv) (declarations : Std.HashMap String Signal)
    (equations : List Equation) : List StateBitSpec :=
  equations.flatMap (equationBits types declarations)

def StateBitSpec.nextValue (spec : StateBitSpec) (env next : ValueEnv) : Bool :=
  match spec.reset with
  | none => (next spec.width spec.name).getLsbD spec.bit
  | some (name,high,value) =>
    if (env 1 name).getLsbD 0 == high then
      (BitVec.ofNat spec.width value).getLsbD spec.bit
    else (next spec.width spec.name).getLsbD spec.bit

def sourceNext (types : TypeEnv) (declarations : Std.HashMap String Signal)
    (equations : List Equation) (env next : ValueEnv) : Array Bool :=
  ((stateBits types declarations equations).map (fun spec => spec.nextValue env next)).toArray

/-- One abstract simultaneous positive-edge update. Reset is evaluated in the
incoming environment; no clock-waveform or IEEE scheduler semantics is hidden. -/
def flopNext (values : Wire → Bool) (flop : DFF) : Bool :=
  match flop.asyncReset with
  | none => values flop.d
  | some (wire,high,value) => if values wire == high then value else values flop.d

def circuitNext (circuit : Circuit) (inputs states : Array Bool) : Array Bool :=
  let values := Backend.evaluate circuit inputs states
  circuit.flops.map (flopNext (fun wire => values[wire]?.getD false))

end LeanEDA.SequentialSemantics
