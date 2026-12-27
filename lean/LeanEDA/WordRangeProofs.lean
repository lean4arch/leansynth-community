import LeanEDA.WordRange
import LeanEDA.WordConstEvalProofs

/-! Every produced range contains the actual unsigned value, for every input
environment and the total sequential semantics of any Word definition table.
The proof does not assume topological order, closed references, or their width
agreement. The executable checker never accepts a caller-supplied range. -/
namespace LeanEDA.WordRange

open LoweringCacheProofs

theorem withConstant_sound (expr : WordIR.Expr width) (env : InputEnv)
    (refs : RefEnv) (known : WordConstEval.KnownRefs) (fallback : Nat)
    (knownSound : ∀ width id value, known width id = some value → refs width id = value)
    (fallbackSound : (expr.eval env refs).toNat < fallback) :
    (expr.eval env refs).toNat < withConstant known expr fallback := by
  cases result : WordConstEval.evalExpr known expr with
  | none => simpa [withConstant, result] using fallbackSound
  | some value =>
    have exactValue := WordConstEval.evalExpr_sound expr env refs known knownSound result
    simp [withConstant, result, exactValue]

theorem toInt_eq_nat_of_lt_half (value : BitVec width)
    (bound : value.toNat < 2^(width-1)) : value.toInt = (value.toNat : Int) := by
  apply BitVec.toInt_eq_toNat_of_lt
  cases width with
  | zero =>
    have zero := value.isLt
    simp only [Nat.pow_zero] at zero
    omega
  | succ width =>
    simp only [Nat.succ_sub_one] at bound
    rw [Nat.pow_succ]
    omega

theorem resizeBound_sound (value : BitVec source) (target : Nat) (signed : Bool)
    (upper : Nat) (bound : value.toNat < upper) :
    (BitVec.ofInt target (if signed then value.toInt else (value.toNat : Int))).toNat <
      resizeBound source target signed upper := by
  cases signed with
  | false =>
    simp only [resizeBound, Bool.not_false, Bool.true_or, if_true, Bool.false_eq_true,
      if_false, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact lt_min (lt_of_le_of_lt (Nat.mod_le _ _) bound) (Nat.mod_lt _ (Nat.two_pow_pos _))
  | true =>
    simp only [resizeBound, Bool.not_true, Bool.false_or, if_true]
    by_cases narrow : target ≤ source
    · simp only [narrow, decide_true, Bool.true_or, if_true]
      change (value.signExtend target).toNat < min upper (2^target)
      rw [BitVec.signExtend_eq_setWidth_of_le value narrow, BitVec.toNat_setWidth]
      exact lt_min (lt_of_le_of_lt (Nat.mod_le _ _) bound) (Nat.mod_lt _ (Nat.two_pow_pos _))
    · simp only [narrow, decide_false, Bool.false_or]
      by_cases nonnegative : upper ≤ 2^(source-1)
      · simp only [nonnegative, decide_true, if_true]
        rw [toInt_eq_nat_of_lt_half value (lt_of_lt_of_le bound nonnegative)]
        simp only [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
        exact lt_min (lt_of_le_of_lt (Nat.mod_le _ _) bound) (Nat.mod_lt _ (Nat.two_pow_pos _))
      · simp only [nonnegative, decide_false, if_false]
        exact BitVec.isLt _

theorem evalExpr_sound (expr : WordIR.Expr width) (env : InputEnv)
    (refs : RefEnv) (known : WordConstEval.KnownRefs) (bounds : BoundRefs)
    (knownSound : ∀ width id value, known width id = some value → refs width id = value)
    (boundsSound : ∀ width id, (refs width id).toNat < bounds width id) :
    (expr.eval env refs).toNat < evalExpr known bounds expr := by
  induction expr with
  | input width name =>
    apply withConstant_sound _ _ _ _ _ knownSound
    exact BitVec.isLt _
  | ref width id =>
    apply withConstant_sound _ _ _ _ _ knownSound
    exact boundsSound width id
  | const value =>
    apply withConstant_sound _ _ _ _ _ knownSound
    exact Nat.lt_succ_self _
  | unary op a _ =>
    apply withConstant_sound _ _ _ _ _ knownSound
    exact BitVec.isLt _
  | binary op a b ia ib =>
    cases op with
    | band =>
      apply withConstant_sound _ _ _ _ _ knownSound
      simp only [WordIR.Expr.eval, BitVec.toNat_and]
      exact lt_min (lt_of_le_of_lt Nat.and_le_left ia) (lt_of_le_of_lt Nat.and_le_right ib)
    | add | sub | mul | bor | bxor =>
      apply withConstant_sound _ _ _ _ _ knownSound
      exact BitVec.isLt _
  | resize signed a ih =>
    apply withConstant_sound _ _ _ _ _ knownSound
    exact resizeBound_sound (a.eval env refs) _ signed _ ih
  | mux condition yes no _ iy ino =>
    apply withConstant_sound _ _ _ _ _ knownSound
    cases hc : WordConstEval.evalExpr known condition with
    | none =>
      simp only [hc, WordIR.Expr.eval]
      split
      · exact lt_of_lt_of_le iy (Nat.le_max_left _ _)
      · exact lt_of_lt_of_le ino (Nat.le_max_right _ _)
    | some value =>
      have exactCondition := WordConstEval.evalExpr_sound condition env refs known knownSound hc
      simp only [hc, WordIR.Expr.eval, exactCondition]
      split <;> assumption
  | shift left arithmetic a amount ia _ =>
    cases left <;> cases arithmetic
    · apply withConstant_sound _ _ _ _ _ knownSound
      simp only [WordIR.Expr.eval, Bool.false_eq_true, if_false, BitVec.toNat_ushiftRight,
        Nat.shiftRight_eq_div_pow]
      exact lt_min (lt_of_le_of_lt (Nat.div_le_self _ _) ia)
        (lt_of_le_of_lt (Nat.div_le_self _ _) (BitVec.isLt (a.eval env refs)))
    · apply withConstant_sound _ _ _ _ _ knownSound
      exact BitVec.isLt _
    · apply withConstant_sound _ _ _ _ _ knownSound
      exact BitVec.isLt _
    · apply withConstant_sound _ _ _ _ _ knownSound
      exact BitVec.isLt _
  | compare op signed a b _ _ =>
    apply withConstant_sound _ _ _ _ _ knownSound
    exact BitVec.isLt _
  | reduce op a _ =>
    apply withConstant_sound _ _ _ _ _ knownSound
    exact BitVec.isLt _
  | concat hi lo ih il =>
    apply withConstant_sound _ _ _ _ _ knownSound
    have upperHi : (hi.eval env refs).toNat ≤ evalExpr known bounds hi - 1 := by omega
    have sumBound := Nat.add_lt_add_of_le_of_lt
      (Nat.mul_le_mul_right (2^lo.bitWidth) upperHi) il
    apply lt_min
    · exact lt_of_le_of_lt (Nat.mod_le _ _) sumBound
    · exact BitVec.isLt _
  | extract lo a ih =>
    apply withConstant_sound _ _ _ _ _ knownSound
    apply lt_min
    · exact lt_of_le_of_lt ((Nat.mod_le _ _).trans (Nat.div_le_self _ _)) ih
    · exact BitVec.isLt _

structure ValuesSound (analysis : Analysis) (actual : Array WordDagSemantics.WordValue) : Prop where
  known : WordConstEval.ValuesSound analysis.1 actual
  size_eq : analysis.2.size = actual.size
  refs : ∀ width id, (WordDagSemantics.valuesRefs actual width id).toNat <
    boundsRefs analysis.2 width id

theorem ValuesSound.empty : ValuesSound (#[], #[]) #[] := by
  refine ⟨WordConstEval.ValuesSound.empty, rfl, ?_⟩
  intro width id
  simpa [boundsRefs, WordDagSemantics.valuesRefs] using Nat.two_pow_pos width

theorem ValuesSound.push (env : InputEnv) (analysis : Analysis)
    (actual : Array WordDagSemantics.WordValue) (word : WordIR.Word)
    (sound : ValuesSound analysis actual) :
    ValuesSound (evalStep analysis word) (WordDagSemantics.evalStep env actual word) := by
  refine ⟨sound.known.push env analysis.1 actual word,
    by simpa [evalStep, WordDagSemantics.evalStep] using sound.size_eq, ?_⟩
  intro width id
  by_cases last : id = analysis.2.size
  · subst id
    have valueBound := evalExpr_sound word.expr env (WordDagSemantics.valuesRefs actual)
      (WordConstEval.valuesRefs analysis.1) (boundsRefs analysis.2) sound.known.refs sound.refs
    simp only [evalStep, boundsRefs, Array.getElem?_push_size]
    rw [sound.size_eq]
    by_cases sameWidth : word.width = width
    · subst width
      simpa [WordDagSemantics.evalStep, WordDagSemantics.valuesRefs,
        WordDagSemantics.WordValue.atWidth] using valueBound
    · simpa [WordDagSemantics.evalStep, WordDagSemantics.valuesRefs,
        WordDagSemantics.WordValue.atWidth, sameWidth] using Nat.two_pow_pos width
  · have notLast : id ≠ actual.size := by simpa [sound.size_eq] using last
    simpa [evalStep, WordDagSemantics.evalStep, boundsRefs, WordDagSemantics.valuesRefs,
      Array.getElem?_push, last, notLast] using sound.refs width id

theorem fold_sound (env : InputEnv) (words : List WordIR.Word)
    (analysis : Analysis) (actual : Array WordDagSemantics.WordValue)
    (sound : ValuesSound analysis actual) :
    ValuesSound (words.foldl evalStep analysis)
      (words.foldl (WordDagSemantics.evalStep env) actual) := by
  induction words generalizing analysis actual with
  | nil => exact sound
  | cons word words ih => exact ih _ _ (sound.push env analysis actual word)

theorem evalWords_sound (env : InputEnv) (words : Array WordIR.Word) :
    ValuesSound (evalWords words) (WordDagSemantics.evalWords env words) :=
  fold_sound env words.toList (#[], #[]) #[] ValuesSound.empty

theorem upperBound_sound (words : Array WordIR.Word) (expr : WordIR.Expr width)
    (env : InputEnv) :
    (expr.eval env (WordDagSemantics.wordRefs env words)).toNat < upperBound words expr :=
  evalExpr_sound expr env (WordDagSemantics.wordRefs env words)
    (WordConstEval.valuesRefs (evalWords words).1) (boundsRefs (evalWords words).2)
    (evalWords_sound env words).known.refs (evalWords_sound env words).refs

theorem indexSafe_sound (words : Array WordIR.Word) (baseWidth : Nat)
    (index : WordIR.Word) (env : InputEnv)
    (safe : indexSafe words baseWidth index = true) :
    (index.expr.eval env (WordDagSemantics.wordRefs env words)).toNat < baseWidth ∧
      (index.signed = true →
        (index.expr.eval env (WordDagSemantics.wordRefs env words)).toNat < 2^(index.width-1)) := by
  have bound := upperBound_sound words index.expr env
  simp only [indexSafe, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true,
    decide_eq_true_eq] at safe
  refine ⟨lt_of_lt_of_le bound safe.1, ?_⟩
  intro signed
  rcases safe.2 with unsigned | positive
  · simp [signed] at unsigned
  · exact lt_of_lt_of_le bound positive

end LeanEDA.WordRange
