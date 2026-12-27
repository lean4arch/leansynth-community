import LeanEDA.WordTableExtension
import LeanEDA.LoweringVerified

/-!
# Semantic invariants while normalization tables and named bindings grow

The source-level input environment is fixed independently of generated gates.
Reference meanings are recomputed from the actual current word table. Old
references and semantically valid lowering-cache entries remain valid when the
table grows; a new named bus can then be published with its proved meaning.

These results close the invariant-transport part of lazy resolution. They do
not, by themselves, establish the meaning of arbitrary RTL normalization or
the correspondence of an external environment to source declarations.
-/
namespace LeanEDA.ContextExtensionProofs

open Backend Synth DagProofs BackendWordProofs LoweringCacheProofs
open WordDagSemantics LoweringProofs

theorem wordPrefix_toList_prefix {before after : Array WordIR.Word}
    (p : WordPrefix before after) : before.toList <+: after.toList := by
  apply List.isPrefix_iff.mpr
  intro id hid
  have hp : after.toList[id]? = before.toList[id]? := by
    simpa using p.lookup id hid
  rw [hp, List.getElem?_eq_getElem hid]

theorem valuesRefs_fold_old (env : InputEnv) (tail : List WordIR.Word)
    (values : Array WordValue) (width id : Nat) (hid : id < values.size) :
    valuesRefs (tail.foldl (evalStep env) values) width id = valuesRefs values width id := by
  induction tail generalizing values with
  | nil => rfl
  | cons node tail ih =>
    rw [List.foldl_cons]
    rw [ih (WordDagSemantics.evalStep env values node) (by simp [WordDagSemantics.evalStep]; omega)]
    exact valuesRefs_push_old values _ width id hid

/-- Sequential table semantics is prefix stable even at a mismatched width. -/
theorem wordRefs_of_prefix (env : InputEnv) {before after : Array WordIR.Word}
    (p : WordPrefix before after) (width id : Nat) (hid : id < before.size) :
    wordRefs env after width id = wordRefs env before width id := by
  obtain ⟨tail, ht⟩ := wordPrefix_toList_prefix p
  unfold wordRefs evalWords
  rw [← ht, List.foldl_append]
  apply valuesRefs_fold_old
  simpa only [evalFold_size,Array.size_empty,Nat.zero_add,Array.length_toList] using hid

theorem eval_of_wordPrefix (env : InputEnv) {before after : Array WordIR.Word}
    (p : WordPrefix before after) {width : Nat} (expr : WordIR.Expr width)
    (hs : RefsBelow before.size expr) :
    expr.eval env (wordRefs env after) = expr.eval env (wordRefs env before) := by
  apply eval_eq_of_refs_eq expr env _ _ hs
  intro width id hid
  exact wordRefs_of_prefix env p width id hid

/-- Transport the real cache while its reference environment changes to the
meaning of an extended word table. No cache value is assumed correct anew. -/
theorem cacheGood_extend {inputs states : Array Bool} {env : InputEnv}
    {before after : Context}
    (h : CacheGood inputs states env (wordRefs env before.words) before)
    (ht : Topological before.words) (p : ContextPrefix before after)
    (hg : Good after.builder) (hc : after.lowered = before.lowered) :
    CacheGood inputs states env (wordRefs env after.words) after := by
  refine ⟨hg, ?_⟩
  intro id bus hlookup
  rw [hc] at hlookup
  obtain ⟨node, hn, hv⟩ := h.cache id bus hlookup
  have hs := (ht id node hn).mono node.expr (Nat.le_of_lt (word_lookup_bound hn))
  refine ⟨node, p.words.lookup_some hn, ?_⟩
  exact (hv.of_prefix p).congr (eval_of_wordPrefix env p.words node.expr hs).symm

/-- The names denote values in a fixed semantic environment; the word-reference
environment is constructed anew from the context's actual current word table. -/
structure DynamicInv (inputs states : Array Bool) (env : InputEnv) (ctx : Context) : Prop where
  topological : Topological ctx.words
  cache : CacheGood inputs states env (wordRefs env ctx.words) ctx
  bindings : ∀ (name : String) (bus : Bus), ctx.values[name]? = some bus →
    BusDenotes inputs states ctx bus.width bus (env bus.width name)

theorem DynamicInv.toFixed {inputs states : Array Bool} {env : InputEnv} {ctx : Context}
    (h : DynamicInv inputs states env ctx) :
    StateInv ctx.words ctx.values inputs states env (wordRefs env ctx.words) ctx :=
  ⟨rfl, rfl, h.cache, h.bindings⟩

/-- A real normalization step can append words and update memo/type metadata,
while retaining already generated gates, bindings and lowering-cache contents. -/
theorem DynamicInv.extend {inputs states : Array Bool} {env : InputEnv}
    {before after : Context} (h : DynamicInv inputs states env before)
    (p : ContextPrefix before after) (ht : Topological after.words)
    (hg : Good after.builder) (hc : after.lowered = before.lowered)
    (hv : after.values = before.values) : DynamicInv inputs states env after := by
  refine ⟨ht, cacheGood_extend h.cache h.topological p hg hc, ?_⟩
  intro name bus hb
  rw [hv] at hb
  exact (h.bindings name bus hb).of_prefix p

theorem DynamicInv.withVisiting {inputs states : Array Bool} {env : InputEnv}
    {ctx : Context} (h : DynamicInv inputs states env ctx)
    (visiting : Std.HashSet String) :
    DynamicInv inputs states env {ctx with visiting := visiting} := by
  have p : ContextPrefix ctx {ctx with visiting := visiting} :=
    ⟨Prefix.refl _,WordPrefix.refl _⟩
  exact h.extend p h.topological h.cache.builder rfl rfl

/-- Publishing a new name uses its proved semantic value and preserves all
other bound names. Replacement also remains sound if the new bus denotes the
same externally specified value. -/
theorem DynamicInv.bind {inputs states : Array Bool} {env : InputEnv}
    {ctx : Context} (h : DynamicInv inputs states env ctx)
    (name : String) (bus : Bus)
    (hb : BusDenotes inputs states ctx bus.width bus (env bus.width name))
    (visiting : Std.HashSet String) :
    DynamicInv inputs states env
      {ctx with values := ctx.values.insert name bus, visiting := visiting} := by
  let next : Context := {ctx with values := ctx.values.insert name bus, visiting := visiting}
  have p : ContextPrefix ctx next := ⟨Prefix.refl _, WordPrefix.refl _⟩
  refine ⟨h.topological, ?_, ?_⟩
  · exact h.cache.of_prefix p h.cache.builder rfl
  · intro key value hv
    change (ctx.values.insert name bus)[key]? = some value at hv
    by_cases he : name = key
    · subst key
      simp only [Std.HashMap.getElem?_insert_self] at hv
      cases hv
      exact hb.of_prefix p
    · have old : ctx.values[key]? = some value := by
        simpa only [Std.HashMap.getElem?_insert, beq_iff_eq, he, if_false] using hv
      exact (h.bindings key value old).of_prefix p

/-- Return from a fixed-table lowering invocation to the growing-context
invariant, so a resolver can safely publish the newly compiled signal. -/
theorem DynamicInv.after_lowered {inputs states : Array Bool} {env : InputEnv}
    {before after : Context} {width : Nat} {bus : Bus} {value : BitVec width}
    (h : DynamicInv inputs states env before)
    (result : Lowered before.words before.values inputs states env
      (wordRefs env before.words) before after width bus value) :
    DynamicInv inputs states env after := by
  refine ⟨?_, ?_, ?_⟩
  · rw [result.inv.words_eq]
    exact h.topological
  · rw [result.inv.words_eq]
    exact result.inv.cache
  · intro name bound hb
    rw [result.inv.values_eq] at hb
    exact result.inv.bindings name bound hb

/-- Production lowering can be used between normalization/name-publication
steps. The enclosing context need not equal any global frozen word/name table. -/
theorem lowerWord_dynamic {inputs states : Array Bool} {env : InputEnv}
    {before after : Context} {width : Nat} {bus : Bus}
    (h : DynamicInv inputs states env before)
    (hinputs : TableInputsPresent before.values before.words)
    (expr : WordIR.Expr width) (hs : InputsPresent before.values expr)
    (run : lowerWord expr before = .ok (bus, after)) :
    DynamicInv inputs states env after ∧ ContextPrefix before after ∧
      BusDenotes inputs states after width bus
        (expr.eval env (wordRefs env before.words)) := by
  have lowered := lowerWord_correct verifiedFeatures verifiedPrimitiveRules
    before.words before.values inputs states env (wordRefs env before.words)
    ((table_all_operators_supported_iff before.values before.words).mpr hinputs)
    (wordRefs_consistent env before.words h.topological) expr h.toFixed
    ((all_operators_supported_iff before.values expr).mpr hs) run
  exact ⟨h.after_lowered lowered, lowered.grows, lowered.denotes⟩

end LeanEDA.ContextExtensionProofs
