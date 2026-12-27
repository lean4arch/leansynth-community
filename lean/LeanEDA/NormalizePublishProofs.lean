import LeanEDA.WordTableExtension

/-!
# The actual normalization publication step

`Synth.internWord` is used by the production normalizer after computing a raw
word. These theorems establish its exact execution, topological/typed table
extension, memo-reference validity, and semantic preservation under the actual
constructed `wordRefs`. Memo validity here records reference shape and type;
it is deliberately not a claim about the RTL expression used as the cache key.
-/
namespace LeanEDA.NormalizePublishProofs

open Synth WordDagSemantics LoweringCacheProofs

abbrev WordKey := RTL.Expr × Nat × Option Bool

def publishedWord (ctx : Context) (raw : WordIR.Word) : WordIR.Word :=
  ⟨raw.width, raw.signed, .ref raw.width ctx.words.size⟩

def publishedContext (ctx : Context) (key : WordKey) (raw : WordIR.Word) : Context :=
  {ctx with
    words := ctx.words.push raw
    rangeCache := ctx.rangeCache.push raw
    wordCache := ctx.wordCache.insert key (publishedWord ctx raw)
    wordNodes := ctx.wordNodes + 1}

/-- The memo value is an actual reference with the stored node's width and sign. -/
def MemoEntry (words : Array WordIR.Word) (result : WordIR.Word) : Prop :=
  ∃ (id : Nat) (node : WordIR.Word), words[id]? = some node ∧
    node.width = result.width ∧ node.signed = result.signed ∧
    result.expr = .ref result.width id

def MemoGood (ctx : Context) : Prop :=
  ∀ (key : WordKey) (result : WordIR.Word), ctx.wordCache[key]? = some result →
    MemoEntry ctx.words result

theorem MemoEntry.of_prefix {before after : Array WordIR.Word}
    (hp : WordPrefix before after) {result : WordIR.Word} (h : MemoEntry before result) :
    MemoEntry after result := by
  obtain ⟨id, node, hn, hw, hs, he⟩ := h
  exact ⟨id, node, hp.lookup_some hn, hw, hs, he⟩

theorem MemoEntry.below {words : Array WordIR.Word} {result : WordIR.Word}
    (h : MemoEntry words result) : RefsBelow words.size result.expr := by
  obtain ⟨id, node, hn, _, _, he⟩ := h
  rw [he]
  exact word_lookup_bound hn

theorem MemoEntry.typed {words : Array WordIR.Word} {result : WordIR.Word}
    (h : MemoEntry words result) : WellTypedRefs words result.expr := by
  obtain ⟨id, node, hn, hw, _, he⟩ := h
  rw [he]
  exact ⟨node, hn, hw⟩

theorem MemoGood.empty (ctx : Context) (h : ctx.wordCache = {}) : MemoGood ctx := by
  intro key result hr
  rw [h] at hr
  simp at hr

theorem MemoGood.of_prefix {before after : Context} (h : MemoGood before)
    (hp : WordPrefix before.words after.words)
    (hc : after.wordCache = before.wordCache) : MemoGood after := by
  intro key result hr
  rw [hc] at hr
  exact (h key result hr).of_prefix hp

theorem publishedWord_entry (ctx : Context) (raw : WordIR.Word) :
    MemoEntry (ctx.words.push raw) (publishedWord ctx raw) := by
  exact ⟨ctx.words.size, raw, by simp, rfl, rfl, rfl⟩

theorem published_memo_good (ctx : Context) (key : WordKey) (raw : WordIR.Word)
    (h : MemoGood ctx) : MemoGood (publishedContext ctx key raw) := by
  intro query result hr
  change (ctx.wordCache.insert key (publishedWord ctx raw))[query]? = some result at hr
  by_cases hk : key = query
  · subst query
    simp only [Std.HashMap.getElem?_insert_self] at hr
    cases hr
    exact publishedWord_entry ctx raw
  · have old : ctx.wordCache[query]? = some result := by
      simpa only [Std.HashMap.getElem?_insert, beq_iff_eq, hk, if_false] using hr
    exact (h query result old).of_prefix (WordPrefix.push _ _)

theorem published_word_prefix (ctx : Context) (key : WordKey) (raw : WordIR.Word) :
    WordPrefix ctx.words (publishedContext ctx key raw).words := WordPrefix.push _ _

theorem published_context_prefix (ctx : Context) (key : WordKey) (raw : WordIR.Word) :
    ContextPrefix ctx (publishedContext ctx key raw) :=
  ⟨DagProofs.Prefix.refl _, WordPrefix.push _ _⟩

theorem published_wellFormed (ctx : Context) (key : WordKey) (raw : WordIR.Word)
    (h : WellFormed ctx.words) (hb : RefsBelow ctx.words.size raw.expr)
    (ht : WellTypedRefs ctx.words raw.expr) :
    WellFormed (publishedContext ctx key raw).words := h.push raw hb ht

/-- No circuit evaluation or guessed reference environment is used to specify the
    new reference. It denotes precisely the raw Word IR value before appending. -/
theorem published_value (ctx : Context) (key : WordKey) (raw : WordIR.Word)
    (env : InputEnv) :
    (publishedWord ctx raw).expr.eval env
      (wordRefs env (publishedContext ctx key raw).words) =
      raw.expr.eval env (wordRefs env ctx.words) := by
  exact wordRefs_push_last env ctx.words raw

/-- Every old expression whose references are in range retains its meaning. -/
theorem published_old_value (ctx : Context) (key : WordKey) (raw : WordIR.Word)
    (env : InputEnv) {width : Nat} (expr : WordIR.Expr width)
    (h : RefsBelow ctx.words.size expr) :
    expr.eval env (wordRefs env (publishedContext ctx key raw).words) =
      expr.eval env (wordRefs env ctx.words) :=
  eval_push_old env ctx.words raw expr h

/-- Exact total execution equation of the production publication function. -/
theorem internWord_run (ctx : Context) (key : WordKey) (raw : WordIR.Word) :
    internWord key raw ctx = .ok (publishedWord ctx raw, publishedContext ctx key raw) := by
  simp [internWord, publishedWord, publishedContext, state_bind_run,
    state_get_run, state_modify_run, state_map_run, state_pure_run]

/-- Actual successful publication preserves the table/memo invariants and gives
    a correctly typed reference with the raw word's constructed semantics. -/
theorem internWord_correct (ctx : Context) (key : WordKey) (raw : WordIR.Word)
    (hw : WellFormed ctx.words) (hm : MemoGood ctx)
    (hb : RefsBelow ctx.words.size raw.expr) (ht : WellTypedRefs ctx.words raw.expr) :
    ∃ (result : WordIR.Word) (after : Context),
      internWord key raw ctx = .ok (result, after) ∧
      ContextPrefix ctx after ∧ WellFormed after.words ∧ MemoGood after ∧
      MemoEntry after.words result ∧ result.width = raw.width ∧
      after.builder = ctx.builder ∧ after.values = ctx.values ∧ after.lowered = ctx.lowered ∧
      (∀ env : InputEnv, (result.expr.eval env (wordRefs env after.words)).toNat =
        (raw.expr.eval env (wordRefs env ctx.words)).toNat) := by
  refine ⟨publishedWord ctx raw, publishedContext ctx key raw,
    internWord_run ctx key raw, published_context_prefix ctx key raw,
    published_wellFormed ctx key raw hw hb ht, published_memo_good ctx key raw hm,
    publishedWord_entry ctx raw, rfl, rfl, rfl, rfl, ?_⟩
  intro env
  exact congrArg BitVec.toNat (published_value ctx key raw env)

/-- Exact cache hit/miss control flow of the total production normalizer. -/
theorem normalizeWith_run (fuel : Nat) (e : RTL.Expr) (cw : Nat) (cs : Option Bool)
    (ctx : Context) :
    normalizeWith (fuel + 1) e cw cs ctx =
      match ctx.wordCache[(e,cw,cs)]? with
      | some result => .ok (result, ctx)
      | none =>
        match normalizeRawWith (fun child w sign => normalizeWith fuel child w sign) e cw cs ctx with
        | .error error => .error error
        | .ok (raw, mid) => internWord (e,cw,cs) raw mid := by
  rw [normalizeWith]
  simp only [state_get_run, state_bind_run, state_pure_run]
  cases hc : ctx.wordCache[(e,cw,cs)]? with
  | some result => rfl
  | none =>
    cases hr : normalizeRawWith (fun child w sign => normalizeWith fuel child w sign) e cw cs ctx with
    | error error => simp [hr, state_bind_run, state_pure_run]
    | ok result => cases result; simp [hr, state_bind_run, state_pure_run]

theorem normalizeWith_hit (fuel : Nat) (e : RTL.Expr) (cw : Nat) (cs : Option Bool)
    {ctx : Context} {result : WordIR.Word}
    (hit : ctx.wordCache[(e,cw,cs)]? = some result) :
    normalizeWith (fuel + 1) e cw cs ctx = .ok (result, ctx) := by
  rw [normalizeWith_run, hit]

theorem normalizeWith_miss (fuel : Nat) (e : RTL.Expr) (cw : Nat) (cs : Option Bool)
    {ctx mid : Context} {raw : WordIR.Word}
    (miss : ctx.wordCache[(e,cw,cs)]? = none)
    (run : normalizeRawWith (fun child w sign => normalizeWith fuel child w sign) e cw cs ctx =
      .ok (raw, mid)) :
    normalizeWith (fuel + 1) e cw cs ctx =
      .ok (publishedWord mid raw, publishedContext mid (e,cw,cs) raw) := by
  rw [normalizeWith_run, miss, run]
  exact internWord_run mid (e,cw,cs) raw

theorem normalizeWith_zero (e : RTL.Expr) (cw : Nat) (cs : Option Bool) (ctx : Context) :
    normalizeWith 0 e cw cs ctx = .error "normalization recursion budget exhausted" := rfl

/-- A real memo hit returns an in-range, correctly typed word reference. -/
theorem normalizeWith_hit_valid (fuel : Nat) (e : RTL.Expr) (cw : Nat) (cs : Option Bool)
    {ctx : Context} {result : WordIR.Word} (hm : MemoGood ctx)
    (hit : ctx.wordCache[(e,cw,cs)]? = some result) :
    normalizeWith (fuel + 1) e cw cs ctx = .ok (result,ctx) ∧
    RefsBelow ctx.words.size result.expr ∧ WellTypedRefs ctx.words result.expr := by
  have entry := hm (e,cw,cs) result hit
  exact ⟨normalizeWith_hit fuel e cw cs hit, entry.below, entry.typed⟩

end LeanEDA.NormalizePublishProofs
