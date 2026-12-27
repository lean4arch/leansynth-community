import LeanEDA.WordIR

/-!
# Total constant evaluation over the Word IR definition table

Unknown inputs and unresolved references remain unknown. Every known value is
stored with its width; references require an exact width match. Definition
tables are folded in their actual sequential evaluation order. A conditional
examines its condition and then only the selected branch, allowing constants
whose unselected branch reads an input.

The evaluator reuses `WordIR.Expr.eval` for closed primitive operations, so
arithmetic and bitvector conversions follow the same semantics as Word IR.
Its correctness proof lives separately in `WordConstEvalProofs`.
-/
namespace LeanEDA.WordConstEval

abbrev KnownValue := (width : Nat) × BitVec width
abbrev KnownValues := Array (Option KnownValue)
abbrev KnownRefs := (width : Nat) → Nat → Option (BitVec width)

def KnownValue.atWidth (entry : KnownValue) (width : Nat) : Option (BitVec width) :=
  if h : entry.1 = width then some (h ▸ entry.2) else none

def valuesRefs (values : KnownValues) : KnownRefs := fun width id =>
  match values[id]? with
  | some (some entry) => entry.atWidth width
  | _ => none

def zeroInput : (width : Nat) → String → BitVec width := fun _ _ => 0

def evalExpr (refs : KnownRefs) : WordIR.Expr width → Option (BitVec width)
  | .input .. => none
  | .ref width id => refs width id
  | .const value => some value
  | .unary op a => do
    let av ← evalExpr refs a
    return (WordIR.Expr.unary op (.const av)).eval zeroInput
  | .binary op a b => do
    let av ← evalExpr refs a
    let bv ← evalExpr refs b
    return (WordIR.Expr.binary op (.const av) (.const bv)).eval zeroInput
  | .resize sign a => do
    let av ← evalExpr refs a
    return (WordIR.Expr.resize sign (.const av)).eval zeroInput
  | .mux condition yes no => do
    let cv ← evalExpr refs condition
    if cv.toNat != 0 then evalExpr refs yes else evalExpr refs no
  | .shift left arithmetic a amount => do
    let av ← evalExpr refs a
    let kv ← evalExpr refs amount
    return (WordIR.Expr.shift left arithmetic (.const av) (.const kv)).eval zeroInput
  | .compare op sign a b => do
    let av ← evalExpr refs a
    let bv ← evalExpr refs b
    return (WordIR.Expr.compare op sign (.const av) (.const bv)).eval zeroInput
  | .reduce op a => do
    let av ← evalExpr refs a
    return (WordIR.Expr.reduce op (.const av)).eval zeroInput
  | .concat hi lo => do
    let hv ← evalExpr refs hi
    let lv ← evalExpr refs lo
    return (WordIR.Expr.concat (.const hv) (.const lv)).eval zeroInput
  | .extract lo a => do
    let av ← evalExpr refs a
    return (WordIR.Expr.extract lo (.const av)).eval zeroInput

def evalStep (values : KnownValues) (word : WordIR.Word) : KnownValues :=
  values.push ((evalExpr (valuesRefs values) word.expr).map (fun value => ⟨word.width, value⟩))

def evalWords (words : Array WordIR.Word) : KnownValues :=
  words.toList.foldl evalStep #[]

def constantValue (words : Array WordIR.Word) (expr : WordIR.Expr width) : Option (BitVec width) :=
  evalExpr (valuesRefs (evalWords words)) expr

end LeanEDA.WordConstEval
