import LeanEDA.BitPrograms
import Mathlib.Data.BitVec
import Mathlib.Data.Fintype.Pi

/-!
Mathematical interfaces for words, finite pins, and synchronous state.

`BitVec`, `Fin`, and `Vector` originate in Lean's foundational libraries. Mathlib
supplies the finite enumeration, algebraic instances, and reusable theorems used
below. These are not newly invented representations of hardware words.
-/
namespace LeanEDA

abbrev PackedWord (width : Nat) := BitVec width
abbrev PinIndex (width : Nat) := Fin width
abbrev RegisterBank (n : Nat) := Fin n → Bool

/-- The abstract meaning of an unsigned add with fixed result width. -/
def addWord {width : Nat} (a b : PackedWord width) : PackedWord width := a + b

theorem addWord_modulo {width : Nat} (a b : PackedWord width) :
    (addWord a b).toNat = (a.toNat + b.toNat) % 2 ^ width := by
  exact BitVec.toNat_add a b

/-- This proof reuses Mathlib's ring instance for `BitVec width`. -/
theorem word_factor {width : Nat} (a b c : PackedWord width) :
    a * b + a * c = a * (b + c) := by
  exact (mul_add a b c).symm

/-- Fixed-width modular arithmetic supports cancellation without no-overflow assumptions. -/
theorem word_cancel {width : Nat} (a b : PackedWord width) :
    a + (b - a) = b := by
  rw [← add_sub_assoc, add_sub_cancel_left]

/-- Structural bit access has an in-range index by construction. -/
def readBit {width : Nat} (word : PackedWord width) (i : PinIndex width) : Bool :=
  word[i.val]

theorem readBit_eq_getLsbD {width : Nat} (word : PackedWord width) (i : PinIndex width) :
    readBit word i = word.getLsbD i.val := by
  exact (BitVec.getLsbD_eq_getElem i.isLt).symm

/-- The finite space used by an exhaustive equivalence certificate checker. -/
def allInputs (n : Nat) : Finset (Fin n → Bool) := Finset.univ

def exhaustiveCheck (n : Nat) (spec impl : (Fin n → Bool) → Bool) : Bool :=
  decide (∀ input ∈ allInputs n, impl input = spec input)

theorem exhaustiveCheck_sound (n : Nat) (spec impl : (Fin n → Bool) → Bool)
    (h : exhaustiveCheck n spec impl = true) :
    ∀ input, impl input = spec input := by
  have h' : ∀ input ∈ allInputs n, impl input = spec input := of_decide_eq_true h
  intro input
  exact h' input (Finset.mem_univ input)

theorem exhaustiveCheck_complete (n : Nat) (spec impl : (Fin n → Bool) → Bool)
    (h : ∀ input, impl input = spec input) : exhaustiveCheck n spec impl = true := by
  apply decide_eq_true
  intro input _
  exact h input

/-- A concrete complete three-input certificate checked by kernel reduction. -/
theorem finite_distributivity_certificate :
    exhaustiveCheck 3 (fun i => i 0 && (i 1 || i 2))
      (fun i => (i 0 && i 1) || (i 0 && i 2)) = true := by
  decide

/-- A deliberately incorrect rewrite is rejected by the same finite checker. -/
theorem false_equivalence_rejected :
    exhaustiveCheck 2 (fun i => i 0 && i 1)
      (fun i => i 0 || i 1) = false := by
  decide

def fullAdder (a b carry : Bool) : Bool × Bool :=
  ((a ^^ b) ^^ carry, (a && b) || ((a ^^ b) && carry))

theorem fullAdder_spec (a b carry : Bool) :
    boolNat (fullAdder a b carry).1 + 2 * boolNat (fullAdder a b carry).2 =
      boolNat a + boolNat b + boolNat carry := by
  cases a <;> cases b <;> cases carry <;> decide

/-- Least-significant bit first, used only as a mathematical ripple reference. -/
def ripple : List Bool → List Bool → Bool → List Bool
  | [], [], carry => [carry]
  | a :: as, b :: bs, carry =>
    let pair := fullAdder a b carry
    pair.1 :: ripple as bs pair.2
  | _, _, _ => []

/-- Arbitrary-length ripple arithmetic, including the final carry output. -/
theorem ripple_correct (as bs : List Bool) (carry : Bool)
    (hlen : as.length = bs.length) :
    bitsValue (ripple as bs carry) = bitsValue as + bitsValue bs + boolNat carry := by
  induction as generalizing bs carry with
  | nil =>
    cases bs with
    | nil => simp [ripple, bitsValue]
    | cons b bs => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := Nat.succ.inj hlen
      have hi := ih bs (fullAdder a b carry).2 hlen'
      have hf := fullAdder_spec a b carry
      simp only [ripple, bitsValue]
      rw [hi]
      omega

/-- A synchronous register transition; reset has priority over enable. -/
def registerNext {width : Nat} (reset enable : Bool)
    (resetValue current data : PackedWord width) : PackedWord width :=
  if reset then resetValue else if enable then data else current

theorem register_reset {width : Nat} (enable : Bool)
    (resetValue current data : PackedWord width) :
    registerNext true enable resetValue current data = resetValue := by
  rfl

theorem register_hold {width : Nat} (resetValue current data : PackedWord width) :
    registerNext false false resetValue current data = current := by
  rfl

theorem register_load {width : Nat} (resetValue current data : PackedWord width) :
    registerNext false true resetValue current data = data := by
  rfl

/-- Inputs precede register bits in the model environment. Out-of-range entries are false. -/
def machineEnv {ni nq : Nat} (input : Fin ni → Bool) (state : RegisterBank nq)
    (idx : Nat) : Bool :=
  if h : idx < ni then input ⟨idx, h⟩
  else if h : idx - ni < nq then state ⟨idx - ni, h⟩
  else false

def logicStep {ni nq : Nat} (next : Fin nq → Expr)
    (state : RegisterBank nq) (input : Fin ni → Bool) : RegisterBank nq :=
  fun i => (next i).eval (machineEnv input state)

def mappedStep {ni nq : Nat} (next : Fin nq → Expr)
    (state : RegisterBank nq) (input : Fin ni → Bool) : RegisterBank nq :=
  fun i => (compile (next i)).eval (machineEnv input state)

theorem mappedStep_correct {ni nq : Nat} (next : Fin nq → Expr)
    (state : RegisterBank nq) (input : Fin ni → Bool) :
    mappedStep next state input = logicStep next state input := by
  funext i
  exact compile_correct _ _

def stateTrace {State Input : Type} (step : State → Input → State)
    (inputs : Nat → Input) (initial : State) : Nat → State
  | 0 => initial
  | t + 1 => step (stateTrace step inputs initial t) (inputs t)

theorem stateTrace_congr {State Input : Type} (f g : State → Input → State)
    (h : ∀ state input, f state input = g state input)
    (inputs : Nat → Input) (initial : State) (t : Nat) :
    stateTrace f inputs initial t = stateTrace g inputs initial t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [stateTrace, ih, h]

/-- Mapping every next-state equation preserves every cycle from every initial state. -/
theorem mappedTrace_correct {ni nq : Nat} (next : Fin nq → Expr)
    (inputs : Nat → (Fin ni → Bool)) (initial : RegisterBank nq) (t : Nat) :
    stateTrace (mappedStep next) inputs initial t =
      stateTrace (logicStep next) inputs initial t := by
  exact stateTrace_congr _ _ (mappedStep_correct next) _ _ _

#print axioms simplify_correct
#print axioms lower_correct
#print axioms compile_correct
#print axioms template_correct
#print axioms addWord_modulo
#print axioms word_factor
#print axioms exhaustiveCheck_sound
#print axioms fullAdder_spec
#print axioms ripple_correct
#print axioms mappedTrace_correct

end LeanEDA
