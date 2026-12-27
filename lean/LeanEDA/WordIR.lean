import Lean

/-! Typed word-level IR, used by the actual compiler before gate lowering. -/
namespace LeanEDA.WordIR
structure Ty where
  width : Nat
  signed : Bool := false
  deriving Repr, BEq, Hashable, Inhabited
inductive BinOp where
  | add | sub | mul | band | bor | bxor
  deriving Repr, BEq, Hashable, Inhabited
inductive UnaryOp where
  | bnot | neg
  deriving Repr, BEq, Hashable, Inhabited
inductive Reduction where
  | all | any | parity
  deriving Repr, BEq, Hashable, Inhabited
inductive Compare where
  | eq | lt
  deriving Repr, BEq, Hashable, Inhabited
inductive Expr : Nat → Type where
  | input (width : Nat) (name : String) : Expr width
  | ref (width : Nat) (id : Nat) : Expr width
  | const (value : BitVec width) : Expr width
  | unary (op : UnaryOp) (a : Expr width) : Expr width
  | binary (op : BinOp) (a b : Expr width) : Expr width
  | resize (signed : Bool) (a : Expr source) : Expr target
  | mux (condition : Expr 1) (yes no : Expr width) : Expr width
  | shift (left arithmetic : Bool) (a : Expr width) (amount : Expr shiftWidth) : Expr width
  | compare (op : Compare) (signed : Bool) (a b : Expr width) : Expr 1
  | reduce (op : Reduction) (a : Expr width) : Expr 1
  | concat (hi : Expr m) (lo : Expr n) : Expr (m+n)
  | extract (lo : Nat) (a : Expr source) : Expr width
  deriving Repr
structure Word where
  width : Nat
  signed : Bool := false
  expr : Expr width
  deriving Repr

def cast (w : Nat) (extendSign : Bool) (a : Word) : Word :=
  ⟨w, a.signed, .resize extendSign a.expr⟩
def Expr.bitWidth {w : Nat} (_ : Expr w) : Nat := w

def Expr.eval (env : (width : Nat) → String → BitVec width)
    (refs : (width : Nat) → Nat → BitVec width := fun _ _ => 0) : Expr width → BitVec width
  | .input w name => env w name
  | .ref w id => refs w id
  | .const x => x
  | .unary op a =>
    let a := a.eval env refs
    match op with | .bnot => ~~~a | .neg => -a
  | .binary op a b =>
    let a := a.eval env refs; let b := b.eval env refs
    match op with
    | .add => a+b | .sub => a-b | .mul => a*b
    | .band => a &&& b | .bor => a ||| b | .bxor => a ^^^ b
  | .resize sign a =>
    let a := a.eval env refs
    BitVec.ofInt _ (if sign then a.toInt else Int.ofNat a.toNat)
  | .mux cond a b => if (cond.eval env refs).toNat != 0 then a.eval env refs else b.eval env refs
  | .shift left arithmetic a amount =>
    let aw := a.bitWidth
    let a := a.eval env refs; let k := (amount.eval env refs).toNat
    if left then a <<< k
    else if arithmetic then
      if k >= aw then BitVec.ofInt _ (if a.toInt < 0 then -1 else 0)
      else BitVec.ofInt _ (a.toInt / (2 : Int)^k)
    else a >>> k
  | .compare op sign a b =>
    let a := a.eval env refs; let b := b.eval env refs
    BitVec.ofNat 1 (if match op with
      | .eq => a == b
      | .lt => if sign then a.toInt < b.toInt else a.toNat < b.toNat
      then 1 else 0)
  | .reduce op a =>
    let aw := a.bitWidth
    let a := a.eval env refs
    let values := (List.range aw).map a.getLsbD
    BitVec.ofNat 1 (if match op with
      | .all => values.all id
      | .any => values.any id
      | .parity => values.foldl Bool.xor false
      then 1 else 0)
  | .concat hi lo => BitVec.ofNat _ ((hi.eval env refs).toNat * 2^lo.bitWidth + (lo.eval env refs).toNat)
  | .extract lo a => BitVec.ofNat _ ((a.eval env refs).toNat / 2^lo)

def Expr.size : Expr width → Nat
  | .input _ _ | .ref _ _ | .const _ => 1
  | .unary _ a | .resize _ a | .reduce _ a | .extract _ a => 1+a.size
  | .binary _ a b | .shift _ _ a b | .compare _ _ a b | .concat a b => 1+a.size+b.size
  | .mux c a b => 1+c.size+a.size+b.size
end LeanEDA.WordIR
