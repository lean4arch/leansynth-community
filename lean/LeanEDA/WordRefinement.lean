import LeanEDA.BitPrograms
import LeanEDA.Proofs
import LeanEDA.WordIR

/-!
Correctness of the executable word algorithms instantiated with Boolean cells.
The production backend instantiates the *same* programs with its NAND-DAG cells.
`BackendWordProofs.lean` supplies the stateful-DAG refinement of these programs.
-/
namespace LeanEDA.WordRefinement
open LeanEDA.BitPrograms

@[simp] theorem sumTemplate_eval (v : Nat → Bool) (a b c : LeanEDA.Expr) :
    (sumTemplate a b c).eval v = ((a.eval v ^^ b.eval v) ^^ c.eval v) := rfl
@[simp] theorem carryTemplate_eval (v : Nat → Bool) (a b c : LeanEDA.Expr) :
    (carryTemplate a b c).eval v =
      ((a.eval v && b.eval v) || ((a.eval v ^^ b.eval v) && c.eval v)) := rfl
@[simp] theorem lessTemplate_eval (v : Nat → Bool) (a b c : LeanEDA.Expr) :
    (lessTemplate a b c).eval v =
      ((!a.eval v && b.eval v) || (!(a.eval v ^^ b.eval v) && c.eval v)) := rfl

@[simp] theorem ripple_nil (carry : Bool) : rippleM boolOps [] [] carry = ([],carry) := rfl
@[simp] theorem ripple_cons (a b carry : Bool) (as bs : List Bool) :
    rippleM boolOps (a::as) (b::bs) carry =
      ((a ^^ b ^^ carry) :: (rippleM boolOps as bs ((a && b) || ((a ^^ b) && carry))).1,
       (rippleM boolOps as bs ((a && b) || ((a ^^ b) && carry))).2) := rfl
@[simp] theorem less_nil (previous : Bool) : lessM boolOps [] [] previous = previous := rfl
@[simp] theorem less_cons (a b previous : Bool) (as bs : List Bool) :
    lessM boolOps (a::as) (b::bs) previous =
      lessM boolOps as bs ((!a && b) || (!(a ^^ b) && previous)) := rfl
@[simp] theorem select_nil (select : Bool) : selectM boolOps select [] [] = [] := rfl
@[simp] theorem select_cons (select a b : Bool) (as bs : List Bool) :
    selectM boolOps select (a::as) (b::bs) =
      (if select then a else b) :: selectM boolOps select as bs := rfl

theorem ripple_length (as bs : List Bool) (carry : Bool) (hlen : as.length = bs.length) :
    (rippleM boolOps as bs carry).1.length = as.length := by
  induction as generalizing bs carry with
  | nil => cases bs <;> simp_all [rippleM, boolOps]
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simpa [rippleM, boolOps] using ih bs ((a && b) || ((a ^^ b) && carry)) (Nat.succ.inj hlen)

/-- The real ripple program, including its output carry, has the full natural
number sum for every equal-length pair of bit lists and either input carry. -/
theorem ripple_value (as bs : List Bool) (carry : Bool) (hlen : as.length = bs.length) :
    bitsValue (rippleM boolOps as bs carry).1 +
      2^as.length * boolNat (rippleM boolOps as bs carry).2 =
      bitsValue as + bitsValue bs + boolNat carry := by
  induction as generalizing bs carry with
  | nil => cases bs <;> simp_all [rippleM, boolOps, bitsValue]
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hi := ih bs ((a && b) || ((a ^^ b) && carry)) (Nat.succ.inj hlen)
      have hf := fullAdder_spec a b carry
      simp only [fullAdder] at hf
      simp only [ripple_cons, bitsValue, List.length_cons]
      rw [Nat.pow_succ]
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at *
      omega

/-- Dropping the final carry is exactly modular `BitVec` addition. -/
theorem ripple_modulo (as bs : List Bool) (carry : Bool) (hlen : as.length = bs.length) :
    BitVec.ofNat as.length (bitsValue (rippleM boolOps as bs carry).1) =
      BitVec.ofNat as.length (bitsValue as) + BitVec.ofNat as.length (bitsValue bs) +
      BitVec.ofNat as.length (boolNat carry) := by
  have h := ripple_value as bs carry hlen
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
  rw [← h]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, Nat.add_mod, Nat.mul_mod]

theorem bitsValue_lt (xs : List Bool) : bitsValue xs < 2^xs.length := by
  induction xs with
  | nil => simp [bitsValue]
  | cons x xs ih =>
    simp only [bitsValue, List.length_cons, Nat.pow_succ]
    cases x <;> simp [boolNat] <;> omega

/-- The LSB-to-MSB comparator also accepts the ordering result of less
significant bits. With `previous=false` it is ordinary unsigned comparison. -/
theorem less_value (as bs : List Bool) (previous : Bool) (hlen : as.length = bs.length) :
    lessM boolOps as bs previous =
      decide (bitsValue as < bitsValue bs ∨ (bitsValue as = bitsValue bs ∧ previous = true)) := by
  induction as generalizing bs previous with
  | nil => cases bs <;> simp_all [lessM, boolOps, bitsValue]
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      rw [less_cons]
      rw [ih bs _ (Nat.succ.inj hlen)]
      rw [decide_eq_decide]
      cases a <;> cases b <;> cases previous <;> simp [bitsValue, boolNat] <;> omega

theorem less_unsigned (as bs : List Bool) (hlen : as.length = bs.length) :
    lessM boolOps as bs false = decide (bitsValue as < bitsValue bs) := by
  simpa using less_value as bs false hlen

theorem select_value (select : Bool) (as bs : List Bool) (hlen : as.length = bs.length) :
    selectM boolOps select as bs = if select then as else bs := by
  induction as generalizing bs with
  | nil => cases bs <;> simp_all [selectM, boolOps]
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      rw [select_cons]
      rw [ih bs (Nat.succ.inj hlen)]
      cases select <;> rfl

/-- Direct bridge to the add constructor of the actual typed Word IR. -/
theorem ripple_wordIR (as bs : List Bool) (hlen : as.length = bs.length)
    (env : (w : Nat) → String → BitVec w) :
    BitVec.ofNat as.length (bitsValue (rippleM boolOps as bs false).1) =
      (WordIR.Expr.binary .add
        (.const (BitVec.ofNat as.length (bitsValue as)))
        (.const (BitVec.ofNat as.length (bitsValue bs)))).eval env := by
  simpa [boolNat, WordIR.Expr.eval] using ripple_modulo as bs false hlen

/-- Direct bridge to the unsigned comparison constructor of the actual Word IR. -/
theorem less_wordIR (as bs : List Bool) (hlen : as.length = bs.length)
    (env : (w : Nat) → String → BitVec w) :
    BitVec.ofNat 1 (boolNat (lessM boolOps as bs false)) =
      (WordIR.Expr.compare .lt false
        (.const (BitVec.ofNat as.length (bitsValue as)))
        (.const (BitVec.ofNat as.length (bitsValue bs)))).eval env := by
  rw [less_unsigned as bs hlen]
  simp [WordIR.Expr.eval, boolNat, Nat.mod_eq_of_lt (bitsValue_lt as),
    Nat.mod_eq_of_lt (by simpa [← hlen] using bitsValue_lt bs)]

/-- Compositional Word IR bridge: arbitrary operand expressions are permitted;
    the premises are exactly the induction hypotheses for their lowered buses. -/
theorem ripple_refines_word_add (as bs : List Bool) (hlen : as.length = bs.length)
    (a b : WordIR.Expr as.length) (env : (w : Nat) → String → BitVec w)
    (refs : (w : Nat) → Nat → BitVec w)
    (ha : BitVec.ofNat as.length (bitsValue as) = a.eval env refs)
    (hb : BitVec.ofNat as.length (bitsValue bs) = b.eval env refs) :
    BitVec.ofNat as.length (bitsValue (rippleM boolOps as bs false).1) =
      (WordIR.Expr.binary .add a b).eval env refs := by
  have h := ripple_modulo as bs false hlen
  simpa [boolNat, WordIR.Expr.eval, ha, hb] using h

theorem less_refines_word_lt (as bs : List Bool) (hlen : as.length = bs.length)
    (a b : WordIR.Expr as.length) (env : (w : Nat) → String → BitVec w)
    (refs : (w : Nat) → Nat → BitVec w)
    (ha : BitVec.ofNat as.length (bitsValue as) = a.eval env refs)
    (hb : BitVec.ofNat as.length (bitsValue bs) = b.eval env refs) :
    BitVec.ofNat 1 (boolNat (lessM boolOps as bs false)) =
      (WordIR.Expr.compare .lt false a b).eval env refs := by
  have h := less_wordIR as bs hlen env
  simpa only [WordIR.Expr.eval, ha, hb] using h

theorem select_refines_word_mux (select : Bool) (as bs : List Bool)
    (hlen : as.length = bs.length)
    (a b : WordIR.Expr as.length) (condition : WordIR.Expr 1)
    (env : (w : Nat) → String → BitVec w) (refs : (w : Nat) → Nat → BitVec w)
    (ha : BitVec.ofNat as.length (bitsValue as) = a.eval env refs)
    (hb : BitVec.ofNat as.length (bitsValue bs) = b.eval env refs)
    (hc : select = ((condition.eval env refs).toNat != 0)) :
    BitVec.ofNat as.length (bitsValue (selectM boolOps select as bs)) =
      (WordIR.Expr.mux condition a b).eval env refs := by
  rw [select_value select as bs hlen]
  simp only [WordIR.Expr.eval, ← hc]
  cases select with
  | false => simpa using hb
  | true => simpa using ha

end LeanEDA.WordRefinement
