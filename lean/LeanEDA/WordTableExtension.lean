import LeanEDA.WordDagSemantics

/-!
# Appending real normalization nodes preserves the Word DAG interpretation

These lemmas concern the actual sequential `evalWords`/`wordRefs` semantics.
They do not assume a reference oracle and do not give RTL normalization its
meaning by reading a generated circuit. Appending a word leaves all old
reference values unchanged, including width-mismatched zero lookups.
-/
namespace LeanEDA.WordDagSemantics

open LoweringCacheProofs

theorem evalStep_size (env : InputEnv) (values : Array WordValue) (word : WordIR.Word) :
    (evalStep env values word).size = values.size + 1 := by
  simp [evalStep]

theorem evalFold_size (env : InputEnv) (words : List WordIR.Word) (values : Array WordValue) :
    (words.foldl (evalStep env) values).size = values.size + words.length := by
  induction words generalizing values with
  | nil => simp
  | cons word words ih =>
    simp only [List.foldl_cons, List.length_cons, ih, evalStep_size]
    omega

theorem evalWords_size (env : InputEnv) (words : Array WordIR.Word) :
    (evalWords env words).size = words.size := by
  simpa only [Array.length_toList, Array.size_empty, Nat.zero_add] using
    evalFold_size env words.toList (#[] : Array WordValue)

theorem evalWords_push (env : InputEnv) (words : Array WordIR.Word) (node : WordIR.Word) :
    evalWords env (words.push node) = evalStep env (evalWords env words) node := by
  simp [evalWords, List.foldl_append]

theorem wordRefs_push_old (env : InputEnv) (words : Array WordIR.Word)
    (node : WordIR.Word) (width id : Nat) (hid : id < words.size) :
    wordRefs env (words.push node) width id = wordRefs env words width id := by
  rw [wordRefs, evalWords_push]
  exact valuesRefs_push_old _ _ width id (by simpa [evalWords_size] using hid)

theorem eval_push_old (env : InputEnv) (words : Array WordIR.Word) (node : WordIR.Word)
    {width : Nat} (expr : WordIR.Expr width) (h : RefsBelow words.size expr) :
    expr.eval env (wordRefs env (words.push node)) = expr.eval env (wordRefs env words) := by
  apply eval_eq_of_refs_eq expr env _ _ h
  intro w id hid
  exact wordRefs_push_old env words node w id hid

/-- The new reference denotes the raw word before publication. -/
theorem wordRefs_push_last (env : InputEnv) (words : Array WordIR.Word)
    (node : WordIR.Word) :
    wordRefs env (words.push node) node.width words.size =
      node.expr.eval env (wordRefs env words) := by
  unfold wordRefs
  rw [evalWords_push]
  change valuesRefs
    ((evalWords env words).push
      ⟨node.width, node.expr.eval env (valuesRefs (evalWords env words))⟩)
    node.width words.size = _
  rw [← evalWords_size env words]
  exact valuesRefs_push_last _ _ _

theorem WellTypedRefs.of_prefix {before after : Array WordIR.Word}
    (hp : WordPrefix before after) {width : Nat} (expr : WordIR.Expr width)
    (h : WellTypedRefs before expr) : WellTypedRefs after expr := by
  induction expr <;> simp_all [WellTypedRefs]
  rename_i width id
  obtain ⟨node, hn, hw⟩ := h
  exact ⟨node, hp.lookup_some hn, hw⟩

theorem WellFormed.empty : WellFormed #[] := by
  refine ⟨Topological.empty, ?_⟩
  intro id node hn
  simp at hn

theorem WellFormed.push {words : Array WordIR.Word} (h : WellFormed words)
    (node : WordIR.Word) (hb : RefsBelow words.size node.expr)
    (ht : WellTypedRefs words node.expr) : WellFormed (words.push node) := by
  refine ⟨h.1.push node hb, ?_⟩
  intro id word hn
  rw [Array.getElem?_push] at hn
  by_cases hi : id = words.size
  · subst id
    simp only [ite_true] at hn
    cases hn
    exact WellTypedRefs.of_prefix (WordPrefix.push words node) node.expr ht
  · rw [if_neg hi] at hn
    exact WellTypedRefs.of_prefix (WordPrefix.push words node) word.expr (h.2 id word hn)

theorem pushed_ref_below (words : Array WordIR.Word) (node : WordIR.Word) :
    RefsBelow (words.push node).size (.ref node.width words.size) := by
  simp [RefsBelow]

theorem pushed_ref_typed (words : Array WordIR.Word) (node : WordIR.Word) :
    WellTypedRefs (words.push node) (.ref node.width words.size) := by
  exact ⟨node, by simp, rfl⟩

end LeanEDA.WordDagSemantics
