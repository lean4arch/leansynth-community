import LeanEDA.WordIR
import Init.Data.BitVec.Bitblast

/-!
# Constant unsigned remainder, constructed and certified in Lean

This module deliberately imports no synthesis implementation.  The production
frontend can call the compiler without a dependency cycle.  Every generated
remainder stage carries the exact unsigned arithmetic contract.  The running
remainder uses only `log2 divisor + 1` bits and the trial subtraction has one
additional carry bit.  A complete, shared Word DAG is returned; there is no
Python arithmetic generator and no finite-input oracle in admission.

The zero-divisor convention is the existing LeanEDA/Lean BitVec convention:
the remainder is the dividend.  Source languages with another convention must
reject zero before calling this compiler.  All statements are two-state.
-/
namespace LeanEDA.ConstantRemainderV51
open WordIR

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

abbrev InputEnv := (width : Nat) → String → BitVec width
abbrev RefEnv := (width : Nat) → Nat → BitVec width

/-- Definitionally the same contract as LoweringCacheProofs.RefsConsistent.
Keeping the small signature here prevents a frontend/import cycle. -/
def Definitions (words : Array Word) (env : InputEnv) (refs : RefEnv) : Prop :=
  ∀ index word, words[index]? = some word → refs word.width index = word.expr.eval env refs

structure Extension (before after : Array Word) : Prop where
  size_le : before.size ≤ after.size
  lookup : ∀ index, index < before.size → after[index]? = before[index]?

theorem Extension.refl (words : Array Word) : Extension words words :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Extension.trans {a b c : Array Word} (ab : Extension a b) (bc : Extension b c) :
    Extension a c := by
  refine ⟨Nat.le_trans ab.size_le bc.size_le, ?_⟩
  intro index bound
  rw [bc.lookup index (Nat.lt_of_lt_of_le bound ab.size_le), ab.lookup index bound]

theorem Extension.push (words : Array Word) (word : Word) :
    Extension words (words.push word) := by
  refine ⟨by simp, ?_⟩
  intro index bound
  rw [Array.getElem?_push, if_neg (Nat.ne_of_lt bound)]

theorem Definitions.of_extension {before after : Array Word}
    (defs : Definitions after env refs) (extension : Extension before after) :
    Definitions before env refs := by
  intro index word found
  have bound : index < before.size := by
    by_cases h : index < before.size
    · exact h
    · have absent : before[index]? = none := Array.getElem?_eq_none (by omega)
      rw [absent] at found
      contradiction
  exact defs index word (by rw [extension.lookup index bound, found])

/-- Publish one value so every future use shares the same actual Word node. -/
def publish (words : Array Word) (expr : Expr width) : Array Word × Expr width :=
  (words.push ⟨width,false,expr⟩, .ref width words.size)

theorem publish_correct (words : Array Word) (expr : Expr width)
    (env : InputEnv) (refs : RefEnv) (defs : Definitions (publish words expr).1 env refs) :
    (publish words expr).2.eval env refs = expr.eval env refs := by
  exact defs words.size ⟨width,false,expr⟩ (by simp [publish])

theorem mux_lt_eval (a b yes no : Expr width) (env : InputEnv) (refs : RefEnv) :
    (Expr.mux (.compare .lt false a b) yes no).eval env refs =
      if (a.eval env refs).toNat < (b.eval env refs).toNat
      then yes.eval env refs else no.eval env refs := by
  by_cases h : (a.eval env refs).toNat < (b.eval env refs).toNat <;>
    simp [Expr.eval, h]

/-- A subtraction is sufficient precisely because the trial value is below 2d. -/
theorem reduce_once_nat (d value : Nat) (bound : value < 2*d) :
    (if value < d then value else value-d) = value % d := by
  by_cases h : value < d
  · simp [h, Nat.mod_eq_of_lt h]
  · rw [if_neg h, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem binary_mod_step (x d : Nat) :
    ((x / 2 % d) * 2 + x % 2) % d = x % d := by
  calc
    ((x / 2 % d) * 2 + x % 2) % d = ((x / 2) * 2 + x % 2) % d := by
      simp [Nat.add_mod, Nat.mul_mod]
    _ = x % d := by rw [Nat.mul_comm (x / 2) 2, Nat.div_add_mod]

/-- The generated trial value has an explicit carry bit. -/
def trial (remainder : Expr remainderWidth) (bit : Expr 1) : Expr (remainderWidth+1) :=
  .concat remainder bit

def step (d : Nat) (remainder : Expr remainderWidth) (bit : Expr 1) : Expr remainderWidth :=
  let value := trial remainder bit
  let divisor : Expr (remainderWidth+1) := .const (BitVec.ofNat _ d)
  .extract 0 (.mux (.compare .lt false value divisor) value (.binary .sub value divisor))

theorem extract_zero_toNat (a : Expr sourceWidth) (env : InputEnv) (refs : RefEnv) :
    ((Expr.extract 0 a : Expr targetWidth).eval env refs).toNat =
      (a.eval env refs).toNat % 2^targetWidth := by
  simp [Expr.eval]

theorem step_correct (d : Nat) (positive : 0 < d) (fits : d < 2^remainderWidth)
    (remainder : Expr remainderWidth) (bit : Expr 1)
    (env : InputEnv) (refs : RefEnv)
    (bound : (remainder.eval env refs).toNat < d) :
    ((step d remainder bit).eval env refs).toNat =
      ((remainder.eval env refs).toNat * 2 + (bit.eval env refs).toNat) % d := by
  let r := (remainder.eval env refs).toNat
  let b := (bit.eval env refs).toNat
  let value := r*2+b
  have hb : b < 2 := by simpa [b] using (bit.eval env refs).isLt
  have hr : r < d := bound
  have hv : value < 2*d := by dsimp [value]; omega
  have hpow : 2^(remainderWidth+1) = 2^remainderWidth*2 := by rw [Nat.pow_succ]
  have hvalue : value < 2^(remainderWidth+1) := by rw [hpow]; omega
  have hd : d < 2^(remainderWidth+1) := by rw [hpow]; omega
  have ht : ((trial remainder bit).eval env refs).toNat = value := by
    simp [trial, Expr.eval, Expr.bitWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvalue,
      value, r, b]
  have hc : (BitVec.ofNat (remainderWidth+1) d).toNat = d := by
    exact Nat.mod_eq_of_lt hd
  have hm : value % d < 2^remainderWidth := Nat.lt_trans (Nat.mod_lt _ positive) fits
  unfold step
  rw [extract_zero_toNat, mux_lt_eval]
  simp only [apply_ite, Expr.eval]
  change (if ((trial remainder bit).eval env refs).toNat < (BitVec.ofNat _ d).toNat
    then ((trial remainder bit).eval env refs).toNat
    else ((trial remainder bit).eval env refs - BitVec.ofNat _ d).toNat) % 2^remainderWidth = _
  rw [ht, hc]
  by_cases h : value < d
  · rw [if_pos h, Nat.mod_eq_of_lt (Nat.lt_trans h fits)]
    exact Nat.mod_eq_of_lt h |>.symm
  · rw [if_neg h, BitVec.toNat_sub_of_le (by
      change (BitVec.ofNat (remainderWidth+1) d).toNat ≤
        ((trial remainder bit).eval env refs).toNat
      rw [ht, hc]
      omega), ht, hc]
    rw [show value-d = value % d by simpa [h] using reduce_once_nat d value hv]
    exact Nat.mod_eq_of_lt hm

/-- A narrow result has an exact Nat residue, independent of the final output cast. -/
structure Narrow (before : Array Word) (a : Expr inputWidth) (d remainderWidth : Nat) where
  words : Array Word
  extension : Extension before words
  expr : Expr remainderWidth
  correct : ∀ env refs, Definitions words env refs →
    (expr.eval env refs).toNat = (a.eval env refs).toNat % d

/-- A structurally terminating compiler; recursion consumes one source bit.
Each round publishes exactly one shared residue. -/
def compileBits (d remainderWidth : Nat) (positive : 0 < d) (fits : d < 2^remainderWidth) :
    (inputWidth : Nat) → (words : Array Word) → (a : Expr inputWidth) →
      Narrow words a d remainderWidth
  | 0, words, a => {
      words, extension := .refl words, expr := .const 0
      correct := by
        intro env refs _
        have h : (a.eval env refs).toNat = 0 := by
          have := (a.eval env refs).isLt
          simp only [Nat.pow_zero] at this
          omega
        simp [Expr.eval, h] }
  | width+1, words, a =>
      let hi : Expr width := .extract 1 a
      let high := compileBits d remainderWidth positive fits width words hi
      let low : Expr 1 := .extract 0 a
      let next := step d high.expr low
      let published := publish high.words next
      { words := published.1
        extension := high.extension.trans (.push high.words ⟨remainderWidth,false,next⟩)
        expr := published.2
        correct := by
          intro env refs defs
          rw [publish_correct high.words next env refs defs]
          have hc := high.correct env refs (defs.of_extension (.push high.words _))
          rw [step_correct d positive fits high.expr low env refs (by
            rw [hc]; exact Nat.mod_lt _ positive), hc]
          have hx := (a.eval env refs).isLt
          have hhi : (hi.eval env refs).toNat = (a.eval env refs).toNat / 2 := by
            simp only [hi, Expr.eval, Nat.pow_one, BitVec.toNat_ofNat]
            apply Nat.mod_eq_of_lt
            have hp : 2^(width+1) = 2^width*2 := Nat.pow_succ _ _
            rw [hp] at hx
            omega
          have hlo : (low.eval env refs).toNat = (a.eval env refs).toNat % 2 := by
            simp [low, Expr.eval]
          rw [hhi, hlo]
          exact binary_mod_step _ _ }

/-- Public contract used by real RTL normalization and by cost-selected variants. -/
structure Remainder (before : Array Word) (a : Expr width) (d : BitVec width) where
  words : Array Word
  extension : Extension before words
  expr : Expr width
  implementation : String
  correct : ∀ env refs, Definitions words env refs →
    expr.eval env refs = a.eval env refs % d

theorem nat_mod_power2_word (x : BitVec width) (k : Nat) :
    BitVec.ofNat width (x.toNat % 2^k) = x &&& BitVec.ofNat width (2^k-1) := by
  rw [← Nat.and_two_pow_sub_one_eq_mod, BitVec.ofNat_and, BitVec.ofNat_toNat]
  simp

/-- The fast path checks the actual truncated machine divisor, not its source spelling. -/
def compilePower2 (words : Array Word) (a : Expr width) (d : BitVec width)
    (k : Nat) (power : d.toNat = 2^k) : Remainder words a d := {
  words, extension := .refl words
  expr := .binary .band a (.const (BitVec.ofNat width (2^k-1)))
  implementation := "power-of-two-mask"
  correct := by
    intro env refs _
    simp only [Expr.eval]
    rw [BitVec.umod_def, power, nat_mod_power2_word] }

def compileNarrow (words : Array Word) (a : Expr width) (d : BitVec width) :
    Remainder words a d :=
  if zero : d.toNat = 0 then
    { words, extension := .refl words, expr := a, implementation := "unsigned-zero-remainder"
      correct := by
        intro env refs _
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_umod, zero] }
  else
    let rw := d.toNat.log2+1
    if power : d.toNat = 2^d.toNat.log2 then
      compilePower2 words a d d.toNat.log2 power
    else
    let compiled := compileBits d.toNat rw (by omega) Nat.lt_log2_self width words a
    { words := compiled.words
      extension := compiled.extension
      expr := .extract 0 compiled.expr
      implementation := "narrow-constant-remainder"
      correct := by
        intro env refs defs
        apply BitVec.eq_of_toNat_eq
        simp only [Expr.eval, Nat.pow_zero, Nat.div_one, BitVec.toNat_ofNat,
          compiled.correct env refs defs, BitVec.toNat_umod]
        exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero zero)) d.isLt) }

/-- Independently construct a full-word restoring baseline using the same
proved recurrence, with no width-range optimization.  This is not selected by
an estimated gate count: callers map both complete circuits when comparing. -/
def compileWide (words : Array Word) (a : Expr width) (d : BitVec width) :
    Remainder words a d :=
  if zero : d.toNat = 0 then
    { words, extension := .refl words, expr := a, implementation := "unsigned-zero-remainder"
      correct := by
        intro env refs _
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_umod, zero] }
  else if power : d.toNat = 2^d.toNat.log2 then
    compilePower2 words a d d.toNat.log2 power
  else
    let compiled := compileBits d.toNat width (Nat.pos_of_ne_zero zero) d.isLt width words a
    { words := compiled.words
      extension := compiled.extension
      expr := compiled.expr
      implementation := "full-word-restoring-remainder"
      correct := by
        intro env refs defs
        apply BitVec.eq_of_toNat_eq
        rw [compiled.correct env refs defs, BitVec.toNat_umod] }

theorem compileBits_words_size (d remainderWidth : Nat) (positive : 0 < d)
    (fits : d < 2^remainderWidth) (inputWidth : Nat) (words : Array Word)
    (a : Expr inputWidth) :
    (compileBits d remainderWidth positive fits inputWidth words a).words.size =
      words.size+inputWidth := by
  induction inputWidth generalizing words with
  | zero => simp [compileBits]
  | succ width ih =>
    simp only [compileBits, publish, Array.size_push, ih]
    omega

/-- Replace a power-of-two coefficient by its exact residue.  This is a Nat
identity, before any finite-width implementation is considered. -/
def foldValue (x split divisor : Nat) : Nat :=
  x % 2^split + (x / 2^split) * (2^split % divisor)

theorem foldValue_mod (x split divisor : Nat) :
    foldValue x split divisor % divisor = x % divisor := by
  unfold foldValue
  calc
    (x % 2^split + (x / 2^split) * (2^split % divisor)) % divisor =
        (x % 2^split + (x / 2^split) * 2^split) % divisor := by
          simp [Nat.add_mod, Nat.mul_mod]
    _ = x % divisor := by rw [Nat.mul_comm (x / 2^split) (2^split), Nat.mod_add_div]

def foldBound (width split divisor : Nat) : Nat :=
  (2^split-1) + (2^(width-split)-1) * (2^split % divisor)

theorem foldValue_le_bound (x width split divisor : Nat)
    (fits : x < 2^width) (valid : split ≤ width) :
    foldValue x split divisor ≤ foldBound width split divisor := by
  have lo := Nat.mod_lt x (Nat.two_pow_pos split)
  have hi : x / 2^split < 2^(width-split) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos split)).mpr
    rw [← Nat.pow_add, Nat.sub_add_cancel valid]
    exact fits
  have hm := Nat.mul_le_mul_right (2^split % divisor)
    (show x / 2^split ≤ 2^(width-split)-1 by omega)
  unfold foldValue foldBound
  omega

def foldExpr (a : Expr width) (split divisor targetWidth : Nat) : Expr targetWidth :=
  .binary .add (.extract 0 (.extract 0 a : Expr split))
    (.binary .mul (.extract split a) (.const (BitVec.ofNat targetWidth (2^split % divisor))))

/-- Every intermediate truncation is accounted for.  Exactness is obtained
only after proving the final mathematical sum fits its selected width. -/
theorem foldExpr_toNat (a : Expr width) (split divisor targetWidth : Nat)
    (env : InputEnv) (refs : RefEnv) :
    ((foldExpr a split divisor targetWidth).eval env refs).toNat =
      foldValue (a.eval env refs).toNat split divisor % 2^targetWidth := by
  simp [foldExpr, foldValue, Expr.eval, BitVec.toNat_add, BitVec.toNat_mul,
    Nat.add_mod, Nat.mul_mod]

def foldedWidth (width split divisor : Nat) : Nat :=
  (foldBound width split divisor).log2+1

/-- This is only a bounded proposal heuristic.  Actual mapped circuit cost
decides whether the resulting candidate is retained by the caller. -/
def chooseSplit (width divisor : Nat) : Nat :=
  (List.range width).foldl (fun best candidate =>
    let current := foldedWidth width candidate divisor
    let previous := foldedWidth width best divisor
    if current < previous || (current == previous &&
        2^candidate % divisor < 2^best % divisor) then candidate else best) 0

structure Folded (before : Array Word) (a : Expr inputWidth) (divisor : Nat) where
  words : Array Word
  extension : Extension before words
  width : Nat
  expr : Expr width
  steps : Nat
  correct : ∀ env refs, Definitions words env refs →
    (expr.eval env refs).toNat % divisor = (a.eval env refs).toNat % divisor

/-- Each accepted step strictly decreases word width; explicit fuel also
limits construction.  At exhaustion the current exact residue is preserved. -/
def compileFolds (words : Array Word) (a : Expr inputWidth) (divisor : Nat) :
    (fuel : Nat) → Folded words a divisor
  | 0 => ⟨words,.refl words,inputWidth,a,0,by intros; rfl⟩
  | fuel+1 =>
    let split := chooseSplit inputWidth divisor
    let target := foldedWidth inputWidth split divisor
    if valid : split ≤ inputWidth then
      if shrinks : target < inputWidth then
        let next := foldExpr a split divisor target
        let published := publish words next
        let rest := compileFolds published.1 published.2 divisor fuel
        { words := rest.words
          extension := (Extension.push words ⟨target,false,next⟩).trans rest.extension
          width := rest.width, expr := rest.expr, steps := rest.steps+1
          correct := by
            intro env refs defs
            rw [rest.correct env refs defs]
            rw [publish_correct words next env refs (defs.of_extension rest.extension)]
            rw [foldExpr_toNat]
            have bound := foldValue_le_bound (a.eval env refs).toNat inputWidth split divisor
              (a.eval env refs).isLt valid
            have fits : foldValue (a.eval env refs).toNat split divisor < 2^target :=
              Nat.lt_of_le_of_lt bound Nat.lt_log2_self
            rw [Nat.mod_eq_of_lt fits]
            exact foldValue_mod _ _ _ }
      else ⟨words,.refl words,inputWidth,a,0,by intros; rfl⟩
    else ⟨words,.refl words,inputWidth,a,0,by intros; rfl⟩

/-- Strict decrease pays for every published fold: folds plus remaining
restoring rounds never exceed the original input width. -/
theorem compileFolds_reservation (words : Array Word) (a : Expr inputWidth)
    (divisor fuel : Nat) :
    (compileFolds words a divisor fuel).words.size +
        (compileFolds words a divisor fuel).width ≤ words.size+inputWidth := by
  induction fuel generalizing inputWidth words with
  | zero => simp [compileFolds]
  | succ fuel ih =>
    simp only [compileFolds]
    split
    · rename_i valid
      split
      · rename_i shrinks
        have h := ih (publish words
          (foldExpr a (chooseSplit inputWidth divisor) divisor
            (foldedWidth inputWidth (chooseSplit inputWidth divisor) divisor))).1
          (publish words
            (foldExpr a (chooseSplit inputWidth divisor) divisor
              (foldedWidth inputWidth (chooseSplit inputWidth divisor) divisor))).2
        simp only [publish, Array.size_push] at h
        dsimp only
        simp only [publish]
        omega
      · simp
    · simp

def compileFolded (words : Array Word) (a : Expr width) (d : BitVec width)
    (maxFoldRounds : Nat := 8) : Remainder words a d :=
  if zero : d.toNat = 0 then compileNarrow words a d
  else if power : d.toNat = 2^d.toNat.log2 then compilePower2 words a d d.toNat.log2 power
  else
    let folded := compileFolds words a d.toNat maxFoldRounds
    let compiled := compileBits d.toNat (d.toNat.log2+1)
      (Nat.pos_of_ne_zero zero) Nat.lt_log2_self folded.width folded.words folded.expr
    { words := compiled.words
      extension := folded.extension.trans compiled.extension
      expr := .extract 0 compiled.expr
      implementation := "coefficient-folded-remainder"
      correct := by
        intro env refs defs
        apply BitVec.eq_of_toNat_eq
        rw [extract_zero_toNat, compiled.correct env refs defs,
          folded.correct env refs (defs.of_extension compiled.extension), BitVec.toNat_umod]
        exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero zero)) d.isLt) }

structure Options where
  maxWidth : Nat := 256
  maxNewWords : Nat := 256
  maxFoldRounds : Nat := 8
  deriving Repr, Inhabited

/-- Refuse before constructing a recurrence if its reservation exceeds budget. -/
def compileNarrowChecked (words : Array Word) (a : Expr width) (d : BitVec width)
    (options : Options := {}) : Except String (Remainder words a d) := do
  if width > options.maxWidth then throw "constant remainder source width budget"
  if d.toNat != 0 && d.toNat != 2^d.toNat.log2 && width > options.maxNewWords then
    throw "constant remainder Word DAG reservation"
  return compileNarrow words a d

def compileWideChecked (words : Array Word) (a : Expr width) (d : BitVec width)
    (options : Options := {}) : Except String (Remainder words a d) := do
  if width > options.maxWidth then throw "constant remainder source width budget"
  if d.toNat != 0 && d.toNat != 2^d.toNat.log2 && width > options.maxNewWords then
    throw "constant remainder Word DAG reservation"
  return compileWide words a d

/-- Width decrease pays for every published fold, so the same reservation as
the narrow compiler suffices.  Fuel exhaustion preserves an exact intermediate
residue and completes it with the certified narrow recurrence. -/
def compileFoldedChecked (words : Array Word) (a : Expr width) (d : BitVec width)
    (options : Options := {}) : Except String (Remainder words a d) := do
  if width > options.maxWidth then throw "constant remainder source width budget"
  if d.toNat != 0 && d.toNat != 2^d.toNat.log2 && width > options.maxNewWords then
    throw "constant remainder Word DAG reservation"
  return compileFolded words a d options.maxFoldRounds

end LeanEDA.ConstantRemainderV51
