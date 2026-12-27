import Lean

/-!
Offline theorem compiler for the synthesis rule library.

Only theorems directly in Boolean or Modular are exported. The compiler reads the
elaborated equality, including all binders, from the kernel environment. There is
no parser for proof text and no table mapping theorem names to patterns. All
variables are universally quantified. A word expression lives in one BitVec
width, with wraparound arithmetic. No coercion to unbounded integers is valid.
-/
namespace LeanSynth.Rewrites

def inv (a : Bool) := !a
def nand (a b : Bool) := !(a && b)
def conj (a b : Bool) := a && b
def disj (a b : Bool) := a || b
def parity (a b : Bool) := Bool.xor a b
def mux (s t f : Bool) := if s then t else f
def plus {w : Nat} (a b : BitVec w) := a + b
def times {w : Nat} (a b : BitVec w) := a * b
def minus {w : Nat} (a b : BitVec w) := a - b

namespace Boolean

-- Reordering is explicit so that an asymmetric cell binding can be replayed.
theorem nand_swap (a b : Bool) : nand a b = nand b a := by decide +revert
theorem and_swap (a b : Bool) : conj a b = conj b a := by decide +revert
theorem or_swap (a b : Bool) : disj a b = disj b a := by decide +revert
theorem xor_swap (a b : Bool) : parity a b = parity b a := by decide +revert

-- Lift gate networks back into wide cuts, including inverted select/data legs.
theorem nand_not (a : Bool) : nand a a = inv a := by decide +revert
theorem nand_and (a b : Bool) : inv (nand a b) = conj a b := by decide +revert
theorem nand_or (a b : Bool) : nand (inv a) (inv b) = disj a b := by decide +revert
theorem nand_tree_or (a b : Bool) : nand (nand a a) (nand b b) = disj a b := by decide +revert
theorem nand_tree_and (a b : Bool) : nand (nand a b) (nand a b) = conj a b := by decide +revert
theorem nand_xor (a b : Bool) :
    nand (nand a (nand a b)) (nand b (nand a b)) = parity a b := by decide +revert
theorem nand_mux (a b c : Bool) :
    nand (nand a b) (nand (inv a) c) = mux a b c := by decide +revert
theorem nand_tree_mux (a b c : Bool) :
    nand (nand a b) (nand (nand a a) c) = mux a b c := by decide +revert
theorem nand_factored (a b c : Bool) :
    nand (nand a b) (nand a c) = conj a (disj b c) := by decide +revert
theorem nand_cancel (a b : Bool) :
    nand a (nand a b) = nand a (inv b) := by decide +revert
theorem nand_consensus (a b : Bool) :
    nand (nand a b) (nand a (inv b)) = a := by decide +revert
theorem nand_absorb (a b : Bool) :
    nand (inv a) (nand a b) = a := by decide +revert
theorem nand_invert (a : Bool) : nand a (inv a) = true := by decide +revert
theorem nand_true (a : Bool) : nand a true = inv a := by decide +revert
theorem nand_false (a : Bool) : nand a false = true := by decide +revert

-- Contraction, complementary literals, absorption and reassociation.
theorem not_true : inv true = false := by decide
theorem not_false : inv false = true := by decide
theorem involution (a : Bool) : inv (inv a) = a := by decide +revert
theorem and_idem (a : Bool) : conj a a = a := by decide +revert
theorem and_true (a : Bool) : conj a true = a := by decide +revert
theorem and_false (a : Bool) : conj a false = false := by decide +revert
theorem and_invert (a : Bool) : conj a (inv a) = false := by decide +revert
theorem and_absorb (a b : Bool) : conj a (disj a b) = a := by decide +revert
theorem and_reduce (a b : Bool) : conj a (disj (inv a) b) = conj a b := by decide +revert
theorem and_dedup (a b : Bool) : conj a (conj a b) = conj a b := by decide +revert
theorem and_cancel (a b : Bool) : conj a (conj (inv a) b) = false := by decide +revert
theorem or_idem (a : Bool) : disj a a = a := by decide +revert
theorem or_true (a : Bool) : disj a true = true := by decide +revert
theorem or_false (a : Bool) : disj a false = a := by decide +revert
theorem or_invert (a : Bool) : disj a (inv a) = true := by decide +revert
theorem or_absorb (a b : Bool) : disj a (conj a b) = a := by decide +revert
theorem or_reduce (a b : Bool) : disj a (conj (inv a) b) = disj a b := by decide +revert
theorem or_dedup (a b : Bool) : disj a (disj a b) = disj a b := by decide +revert
theorem or_cancel (a b : Bool) : disj a (disj (inv a) b) = true := by decide +revert
theorem de_morgan_or (a b : Bool) : disj (inv a) (inv b) = inv (conj a b) := by decide +revert
theorem de_morgan_and (a b : Bool) : conj (inv a) (inv b) = inv (disj a b) := by decide +revert
theorem and_factor (a b c : Bool) :
    disj (conj a b) (conj a c) = conj a (disj b c) := by decide +revert
theorem or_factor (a b c : Bool) :
    conj (disj a b) (disj a c) = disj a (conj b c) := by decide +revert
theorem consensus (a b c : Bool) :
    disj (disj (conj a b) (conj (inv a) c)) (conj b c) =
    disj (conj a b) (conj (inv a) c) := by decide +revert
theorem and_assoc (a b c : Bool) : conj (conj a b) c = conj a (conj b c) := by decide +revert
theorem or_assoc (a b c : Bool) : disj (disj a b) c = disj a (disj b c) := by decide +revert
theorem and_balance (a b c d : Bool) :
    conj (conj (conj a b) c) d = conj (conj a b) (conj c d) := by decide +revert
theorem or_balance (a b c d : Bool) :
    disj (disj (disj a b) c) d = disj (disj a b) (disj c d) := by decide +revert

-- Carry, sum and control rewrites.
theorem xor_idem (a : Bool) : parity a a = false := by decide +revert
theorem xor_true (a : Bool) : parity a true = inv a := by decide +revert
theorem xor_false (a : Bool) : parity a false = a := by decide +revert
theorem xor_invert (a : Bool) : parity a (inv a) = true := by decide +revert
theorem xor_cancel (a b : Bool) : parity a (parity a b) = b := by decide +revert
theorem xor_assoc (a b c : Bool) : parity (parity a b) c = parity a (parity b c) := by decide +revert
theorem xor_complement (a b : Bool) : parity (inv a) (inv b) = parity a b := by decide +revert
theorem xor_sum (a b : Bool) :
    disj (conj a (inv b)) (conj (inv a) b) = parity a b := by decide +revert
theorem xor_product (a b : Bool) :
    conj (disj a b) (inv (conj a b)) = parity a b := by decide +revert
theorem carry (a b c : Bool) :
    disj (conj a b) (conj (parity a b) c) = disj (conj a b) (conj (disj a b) c) := by decide +revert
theorem mux_ite (a b c : Bool) :
    disj (conj a b) (conj (inv a) c) = mux a b c := by decide +revert
theorem mux_pos (a b c : Bool) :
    conj (disj (inv a) b) (disj a c) = mux a b c := by decide +revert
theorem mux_same (a b : Bool) : mux a b b = b := by decide +revert
theorem mux_phase (a b c : Bool) : mux (inv a) b c = mux a c b := by decide +revert
theorem mux_identity (a : Bool) : mux a true false = a := by decide +revert
theorem mux_xor (a b : Bool) : mux a (inv b) b = parity a b := by decide +revert
theorem mux_true (a b : Bool) : mux a true b = disj a b := by decide +revert
theorem mux_false (a b : Bool) : mux a b false = conj a b := by decide +revert
theorem mux_left (a b c : Bool) : mux a (mux a b c) c = mux a b c := by decide +revert
theorem mux_select_true (a b c d : Bool) :
    mux a (mux a b c) d = mux a b d := by decide +revert
theorem mux_select_false (a b c d : Bool) :
    mux a b (mux a c d) = mux a b d := by decide +revert
theorem mux_factor (a b c d : Bool) :
    mux a (conj b c) (conj b d) = conj b (mux a c d) := by decide +revert
theorem mux_combine (a b c d : Bool) :
    mux a (mux b c d) d = mux (conj a b) c d := by decide +revert
end Boolean

namespace Modular
theorem mul_sub {w : Nat} (a b c : BitVec w) :
    times a (minus b c) = minus (times a b) (times a c) := BitVec.mul_sub
theorem mul_add {w : Nat} (a b c : BitVec w) :
    times a (plus b c) = plus (times a b) (times a c) := BitVec.mul_add
theorem add_mul {w : Nat} (a b c : BitVec w) :
    times (plus a b) c = plus (times a c) (times b c) := BitVec.add_mul
theorem add_assoc {w : Nat} (a b c : BitVec w) :
    plus (plus a b) c = plus a (plus b c) := BitVec.add_assoc a b c
theorem sub_sub {w : Nat} (a b c : BitVec w) :
    minus (minus a b) c = minus a (plus b c) := BitVec.sub_sub a b c
theorem sub_add_cancel {w : Nat} (a b : BitVec w) :
    plus (minus a b) b = a := BitVec.sub_add_cancel a b
theorem add_sub_cancel {w : Nat} (a b : BitVec w) :
    minus (plus a b) b = a := BitVec.add_sub_cancel a b
end Modular

open Lean Meta

-- Operations and arities define the only accepted typed expression grammar.
def alphabet : List (Name × String × Nat) :=
  [(``inv, "not", 1), (``nand, "nand", 2), (``conj, "and", 2),
   (``disj, "or", 2), (``parity, "xor", 2), (``mux, "mux", 3),
   (``plus, "add", 2), (``times, "mul", 2), (``minus, "sub", 2)]

partial def pattern (vars : Array Expr) (width : Option Expr) (e : Expr) :
    MetaM (Json × Nat) := do
  let e := e.consumeMData
  for i in [:vars.size] do
    if vars[i]! == e then
      return (Json.str (#["a", "b", "c", "d"][i]!), 1)
  if e.isConstOf ``Bool.true then return (.str "1", 1)
  if e.isConstOf ``Bool.false then return (.str "0", 1)
  let some n := e.getAppFn.constName? | throwError "invalid pattern {e}"
  let some (_, tag, arity) := alphabet.find? (fun op => op.1 == n)
    | throwError "unknown operator {n}"
  let args := e.getAppArgs
  if args.size != arity + width.toArray.size then throwError "arity mismatch {e}"
  if let some w := width then
    unless args[0]! == w do throwError "mixed word widths"
  let mut encoded := #[Json.str tag]
  let mut size := 1
  for arg in args.extract (args.size - arity) args.size do
    let (item, cost) ← pattern vars width arg
    encoded := encoded.push item
    size := size + cost
  return (.arr encoded, size)

def exportRule (name : Name) (word : Bool) : MetaM Unit := do
  let ci ← getConstInfo name
  let axioms ← collectAxioms name
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "unsupported axiom {ax} in {name}"
  forallTelescope ci.type fun all conclusion => do
    let some (ty, l, r) := conclusion.eq? | throwError "expected equality in {name}"
    let width := if word then all[0]? else none
    if word then
      let some w := width | throwError "missing width"
      unless (← inferType w).isConstOf ``Nat && ty == mkApp (mkConst ``BitVec) w do
        throwError "expected a uniform BitVec equality in {name}"
    else unless ty.isConstOf ``Bool do throwError "expected Boolean theorem in {name}"
    let vars := all.extract width.toArray.size all.size
    if vars.size > 4 then throwError "too many rule variables in {name}"
    for v in vars do
      unless (← inferType v) == ty do throwError "unsupported binder or premise in {name}"
    let (lhs, s) ← pattern vars width l
    let (rhs, t) ← pattern vars width r
    -- Larger patterns contract first. Ties preserve the proved orientation.
    let obj := Json.mkObj [
      ("domain", .str (if word then "word_rules" else "rules")),
      ("name", .str name.getString!), ("theorem", .str name.toString),
      ("direction", .str (if s < t then "reverse" else "forward")),
      ("lhs", if s < t then rhs else lhs), ("rhs", if s < t then lhs else rhs)]
    IO.println ("LEAN_RULE " ++ obj.compress)

run_meta do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc k v =>
    if v.isTheorem && [`LeanSynth.Rewrites.Boolean, `LeanSynth.Rewrites.Modular].contains k.getPrefix
    then acc.push k else acc
  for n in names do
    exportRule n (n.getPrefix == `LeanSynth.Rewrites.Modular)

end LeanSynth.Rewrites
