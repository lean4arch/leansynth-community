import LeanEDA.WordConstEval
import LeanEDA.WordDagSemantics

/-! Soundness of successful Word IR constant evaluation, for every input
environment. The proof compares the two sequential table folds; it needs no
acyclicity, topological, width-validity, or input-independence premise. -/
namespace LeanEDA.WordConstEval

open LoweringCacheProofs

theorem evalExpr_sound (expr : WordIR.Expr width) (env : InputEnv)
    (refs : RefEnv) (known : KnownRefs)
    (sound : ∀ width id value, known width id = some value → refs width id = value) :
    ∀ {value : BitVec width}, evalExpr known expr = some value → expr.eval env refs = value := by
  induction expr with
  | input => simp [evalExpr]
  | ref width id =>
    intro value h
    exact sound width id value h
  | const value => simp [evalExpr, WordIR.Expr.eval]
  | unary op a ih =>
    cases ha : evalExpr known a <;> simp_all [evalExpr, WordIR.Expr.eval]
  | binary op a b ia ib =>
    cases ha : evalExpr known a <;> cases hb : evalExpr known b <;>
      simp_all [evalExpr, WordIR.Expr.eval]
  | resize sign a ih =>
    cases ha : evalExpr known a <;> simp_all [evalExpr, WordIR.Expr.eval]
  | mux condition yes no ic iy ino =>
    intro value h
    cases hc : evalExpr known condition with
    | none => simp [evalExpr, hc] at h
    | some cv =>
      have he := ic hc
      by_cases hz : cv.toNat = 0
      · have hs : evalExpr known no = some value := by simpa [evalExpr, hc, hz] using h
        simpa [WordIR.Expr.eval, he, hz] using ino hs
      · have hs : evalExpr known yes = some value := by simpa [evalExpr, hc, hz] using h
        simpa [WordIR.Expr.eval, he, hz] using iy hs
  | shift left arithmetic a amount ia ik =>
    cases ha : evalExpr known a <;> cases hk : evalExpr known amount <;>
      simp_all [evalExpr, WordIR.Expr.eval, WordIR.Expr.bitWidth]
  | compare op sign a b ia ib =>
    cases ha : evalExpr known a <;> cases hb : evalExpr known b <;>
      simp_all [evalExpr, WordIR.Expr.eval]
  | reduce op a ih =>
    cases ha : evalExpr known a <;>
      simp_all [evalExpr, WordIR.Expr.eval, WordIR.Expr.bitWidth]
  | concat hi lo ih il =>
    cases hh : evalExpr known hi <;> cases hl : evalExpr known lo <;>
      simp_all [evalExpr, WordIR.Expr.eval, WordIR.Expr.bitWidth]
  | extract lo a ih =>
    cases ha : evalExpr known a <;> simp_all [evalExpr, WordIR.Expr.eval]

structure ValuesSound (known : KnownValues) (actual : Array WordDagSemantics.WordValue) : Prop where
  size_eq : known.size = actual.size
  refs : ∀ width id value, valuesRefs known width id = some value →
    WordDagSemantics.valuesRefs actual width id = value

theorem ValuesSound.empty : ValuesSound #[] #[] := by
  refine ⟨rfl, ?_⟩
  intro width id value h
  simp [valuesRefs] at h

theorem ValuesSound.push (env : InputEnv) (known : KnownValues)
    (actual : Array WordDagSemantics.WordValue) (word : WordIR.Word)
    (sound : ValuesSound known actual) :
    ValuesSound (evalStep known word) (WordDagSemantics.evalStep env actual word) := by
  refine ⟨by simpa [evalStep, WordDagSemantics.evalStep] using sound.size_eq, ?_⟩
  intro width id value h
  by_cases hi : id = known.size
  · subst id
    simp only [evalStep, valuesRefs, Array.getElem?_push_size] at h
    cases hc : evalExpr (valuesRefs known) word.expr with
    | none => simp [hc] at h
    | some cv =>
      have he := evalExpr_sound word.expr env (WordDagSemantics.valuesRefs actual)
        (valuesRefs known) sound.refs hc
      simp only [hc] at h
      change (if hw : word.width = width then some (hw ▸ cv) else none) = some value at h
      split at h <;> rename_i hw
      · subst width
        simp only [eq_rec_constant, Option.some.injEq] at h
        subst value
        simpa [WordDagSemantics.evalStep, sound.size_eq,
          WordDagSemantics.valuesRefs, WordDagSemantics.WordValue.atWidth] using he
      · simp at h
  · have hi' : id ≠ actual.size := by simpa [sound.size_eq] using hi
    have old : valuesRefs known width id = some value := by
      simpa [evalStep, valuesRefs, Array.getElem?_push, hi] using h
    simpa [WordDagSemantics.evalStep, WordDagSemantics.valuesRefs,
      Array.getElem?_push, hi'] using sound.refs width id value old

theorem fold_sound (env : InputEnv) (words : List WordIR.Word)
    (known : KnownValues) (actual : Array WordDagSemantics.WordValue)
    (sound : ValuesSound known actual) :
    ValuesSound (words.foldl evalStep known)
      (words.foldl (WordDagSemantics.evalStep env) actual) := by
  induction words generalizing known actual with
  | nil => exact sound
  | cons word words ih =>
    exact ih _ _ (sound.push env known actual word)

theorem evalWords_sound (env : InputEnv) (words : Array WordIR.Word) :
    ValuesSound (evalWords words) (WordDagSemantics.evalWords env words) :=
  fold_sound env words.toList #[] #[] ValuesSound.empty

theorem constantValue_sound (words : Array WordIR.Word) (expr : WordIR.Expr width)
    (env : InputEnv) {value : BitVec width}
    (result : constantValue words expr = some value) :
    expr.eval env (WordDagSemantics.wordRefs env words) = value :=
  evalExpr_sound expr env (WordDagSemantics.wordRefs env words)
    (valuesRefs (evalWords words)) (evalWords_sound env words).refs result

end LeanEDA.WordConstEval
