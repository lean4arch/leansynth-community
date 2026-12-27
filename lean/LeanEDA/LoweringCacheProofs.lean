import LeanEDA.Synth
import LeanEDA.BackendBusProofs

/-!
# Reference-cache invariants for the real Word IR lowering state

The denotation reads the actual `Context.builder` using `Backend.evaluate`.
The input/state assignment and Word IR environments are parameters. Cached
entries are checked against the actual append-only `Context.words` table;
HashMap hits are not treated as an unchecked semantic oracle.

This module does not claim frontend normalization correctness or supply the
input resolver's denotation contract. Those are separate obligations.
-/
namespace LeanEDA.LoweringCacheProofs

open Backend Synth DagProofs BackendWordProofs

abbrev InputEnv := (width : Nat) → String → BitVec width
abbrev RefEnv := (width : Nat) → Nat → BitVec width

def contextValues (inputs states : Array Bool) (ctx : Context) : Wire → Bool :=
  arrayValues (evaluate ctx.builder.circuit inputs states)

structure BusDenotes (inputs states : Array Bool) (ctx : Context)
    (width : Nat) (bus : Bus) (value : BitVec width) : Prop where
  width_eq : bus.width = width
  bounds : Bounded ctx.builder.circuit.nodes.size bus.bits.toList
  correct : busWord width bus (contextValues inputs states ctx) = value

/-- Extending the normalization table preserves all existing Word IR definitions. -/
structure WordPrefix (before after : Array WordIR.Word) : Prop where
  size_le : before.size ≤ after.size
  lookup : ∀ i, i < before.size → after[i]? = before[i]?

theorem WordPrefix.refl (words : Array WordIR.Word) : WordPrefix words words :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem WordPrefix.trans {a b c : Array WordIR.Word}
    (ab : WordPrefix a b) (bc : WordPrefix b c) : WordPrefix a c := by
  refine ⟨Nat.le_trans ab.size_le bc.size_le, ?_⟩
  intro i hi
  rw [bc.lookup i (Nat.lt_of_lt_of_le hi ab.size_le), ab.lookup i hi]

theorem WordPrefix.push (words : Array WordIR.Word) (node : WordIR.Word) :
    WordPrefix words (words.push node) := by
  refine ⟨by simp, ?_⟩
  intro i hi
  rw [Array.getElem?_push, if_neg (Nat.ne_of_lt hi)]

theorem word_lookup_bound {words : Array WordIR.Word} {i : Nat} {node : WordIR.Word}
    (h : words[i]? = some node) : i < words.size := by
  by_cases hi : i < words.size
  · exact hi
  · have hn : words[i]? = none := Array.getElem?_eq_none (by omega)
    rw [hn] at h
    contradiction

theorem WordPrefix.lookup_some {before after : Array WordIR.Word}
    (p : WordPrefix before after) {i : Nat} {node : WordIR.Word}
    (h : before[i]? = some node) : after[i]? = some node := by
  rw [p.lookup i (word_lookup_bound h), h]

structure ContextPrefix (before after : Context) : Prop where
  graph : Prefix before.builder.circuit.nodes after.builder.circuit.nodes
  words : WordPrefix before.words after.words

theorem ContextPrefix.refl (ctx : Context) : ContextPrefix ctx ctx :=
  ⟨Prefix.refl _, WordPrefix.refl _⟩

theorem ContextPrefix.trans {a b c : Context}
    (ab : ContextPrefix a b) (bc : ContextPrefix b c) : ContextPrefix a c :=
  ⟨ab.graph.trans bc.graph, ab.words.trans bc.words⟩

theorem ContextPrefix.withLowered (ctx : Context) (cache : Std.HashMap Nat Bus) :
    ContextPrefix ctx {ctx with lowered := cache} :=
  ⟨Prefix.refl _, WordPrefix.refl _⟩

theorem ContextPrefix.withBuilder (ctx : Context) (builder : Builder)
    (p : Prefix ctx.builder.circuit.nodes builder.circuit.nodes) :
    ContextPrefix ctx {ctx with builder := builder} := ⟨p, WordPrefix.refl _⟩

theorem ContextPrefix.pushWord (ctx : Context) (node : WordIR.Word) :
    ContextPrefix ctx {ctx with words := ctx.words.push node, rangeCache := ctx.rangeCache.push node} :=
  ⟨Prefix.refl _, WordPrefix.push _ _⟩

theorem contextValues_prefix {before after : Context} (p : ContextPrefix before after)
    (inputs states : Array Bool) (wire : Wire) (hw : wire < before.builder.circuit.nodes.size) :
    contextValues inputs states after wire = contextValues inputs states before wire :=
  evaluate_prefix _ _ inputs states p.graph wire hw

theorem busWord_context_prefix {before after : Context} (p : ContextPrefix before after)
    (inputs states : Array Bool) (width : Nat) (bus : Bus)
    (hb : Bounded before.builder.circuit.nodes.size bus.bits.toList) :
    busWord width bus (contextValues inputs states after) =
      busWord width bus (contextValues inputs states before) :=
  busWord_evaluate_prefix _ _ inputs states p.graph width bus hb

theorem BusDenotes.of_prefix {inputs states : Array Bool} {before after : Context}
    {width : Nat} {bus : Bus} {value : BitVec width}
    (h : BusDenotes inputs states before width bus value) (p : ContextPrefix before after) :
    BusDenotes inputs states after width bus value := by
  refine ⟨h.width_eq, Bounded.mono p.graph.size_le h.bounds, ?_⟩
  rw [busWord_context_prefix p inputs states width bus h.bounds, h.correct]

theorem BusDenotes.congr {inputs states : Array Bool} {ctx : Context}
    {width : Nat} {bus : Bus} {a b : BitVec width}
    (h : BusDenotes inputs states ctx width bus a) (heq : a = b) :
    BusDenotes inputs states ctx width bus b := by
  cases heq
  exact h

/-- Every table reference has the value assigned to its stored expression.
    This condition only speaks about valid table widths and indices. -/
def RefsConsistent (words : Array WordIR.Word) (env : InputEnv) (refs : RefEnv) : Prop :=
  ∀ id node, words[id]? = some node → refs node.width id = node.expr.eval env refs

theorem RefsConsistent.of_prefix {before after : Array WordIR.Word}
    {env : InputEnv} {refs : RefEnv} (h : RefsConsistent after env refs)
    (p : WordPrefix before after) : RefsConsistent before env refs := by
  intro id node hn
  exact h id node (p.lookup_some hn)

theorem RefsConsistent.push {words : Array WordIR.Word} {env : InputEnv} {refs : RefEnv}
    (h : RefsConsistent words env refs) (node : WordIR.Word)
    (hn : refs node.width words.size = node.expr.eval env refs) :
    RefsConsistent (words.push node) env refs := by
  intro id value hv
  rw [Array.getElem?_push] at hv
  by_cases hi : id = words.size
  · subst id
    simp only [ite_true] at hv
    cases hv
    exact hn
  · rw [if_neg hi] at hv
    exact h id value hv

structure CacheGood (inputs states : Array Bool) (env : InputEnv) (refs : RefEnv)
    (ctx : Context) : Prop where
  builder : Good ctx.builder
  cache : ∀ (id : Nat) (bus : Bus), ctx.lowered[id]? = some bus →
    ∃ node : WordIR.Word, ctx.words[id]? = some node ∧
      BusDenotes inputs states ctx node.width bus (node.expr.eval env refs)

theorem CacheGood.empty (inputs states : Array Bool) (env : InputEnv) (refs : RefEnv)
    (ctx : Context) (hg : Good ctx.builder) (he : ctx.lowered = {}) :
    CacheGood inputs states env refs ctx := by
  refine ⟨hg, ?_⟩
  intro id bus hb
  rw [he] at hb
  simp at hb

/-- Any unchanged cache remains valid while the graph and word table grow. -/
theorem CacheGood.of_prefix {inputs states : Array Bool} {env : InputEnv} {refs : RefEnv}
    {before after : Context} (h : CacheGood inputs states env refs before)
    (p : ContextPrefix before after) (hg : Good after.builder)
    (hc : after.lowered = before.lowered) : CacheGood inputs states env refs after := by
  refine ⟨hg, ?_⟩
  intro id bus hb
  rw [hc] at hb
  obtain ⟨node, hn, hv⟩ := h.cache id bus hb
  exact ⟨node, p.words.lookup_some hn, hv.of_prefix p⟩

/-- Real HashMap insertion preserves all previous entries and certifies the new one. -/
theorem CacheGood.insert {inputs states : Array Bool} {env : InputEnv} {refs : RefEnv}
    {ctx : Context} (h : CacheGood inputs states env refs ctx)
    (id : Nat) (node : WordIR.Word) (bus : Bus) (hn : ctx.words[id]? = some node)
    (hv : BusDenotes inputs states ctx node.width bus (node.expr.eval env refs)) :
    CacheGood inputs states env refs {ctx with lowered := ctx.lowered.insert id bus} := by
  refine ⟨h.builder, ?_⟩
  intro key cached hc
  change (ctx.lowered.insert id bus)[key]? = some cached at hc
  by_cases hi : id = key
  · subst key
    simp only [Std.HashMap.getElem?_insert_self] at hc
    cases hc
    exact ⟨node, hn, hv.of_prefix (ContextPrefix.withLowered _ _)⟩
  · have old : ctx.lowered[key]? = some cached := by
      simpa only [Std.HashMap.getElem?_insert, beq_iff_eq, hi, if_false] using hc
    obtain ⟨oldNode, oldLookup, oldValue⟩ := h.cache key cached old
    exact ⟨oldNode, oldLookup, oldValue.of_prefix (ContextPrefix.withLowered _ _)⟩

/-- The table/width checks in the production reference branch make a cache hit
    a correctly typed value of `WordIR.Expr.ref`. -/
theorem CacheGood.hit {inputs states : Array Bool} {env : InputEnv} {refs : RefEnv}
    {ctx : Context} (h : CacheGood inputs states env refs ctx)
    (hr : RefsConsistent ctx.words env refs) {width id : Nat} {node : WordIR.Word} {bus : Bus}
    (hn : ctx.words[id]? = some node) (hw : node.width = width)
    (hc : ctx.lowered[id]? = some bus) :
    BusDenotes inputs states ctx width bus (refs width id) := by
  obtain ⟨cachedNode, cachedLookup, cachedValue⟩ := h.cache id bus hc
  have he : cachedNode = node := Option.some.inj (cachedLookup.symm.trans hn)
  cases he
  cases hw
  exact cachedValue.congr (hr id node hn).symm

theorem CacheGood.zero {inputs states : Array Bool} {env : InputEnv} {refs : RefEnv}
    {ctx : Context} (h : CacheGood inputs states env refs ctx) :
    contextValues inputs states ctx 0 = false :=
  (evaluate_realizes _ _ _ h.builder.topological) 0 (.const false) h.builder.zero

theorem CacheGood.one {inputs states : Array Bool} {env : InputEnv} {refs : RefEnv}
    {ctx : Context} (h : CacheGood inputs states env refs ctx) :
    contextValues inputs states ctx 1 = true :=
  (evaluate_realizes _ _ _ h.builder.topological) 1 (.const true) h.builder.one

theorem state_bind_run (f : S α) (g : α → S β) (ctx : Context) :
    (f >>= g) ctx = match f ctx with
      | .error error => .error error
      | .ok (value, next) => g value next := by
  simp only [Bind.bind, StateT.bind]
  cases f ctx with
  | error error => rfl
  | ok result => cases result; rfl

theorem state_map_run (f : α → β) (g : S α) (ctx : Context) :
    (f <$> g) ctx = match g ctx with
      | .error error => .error error
      | .ok (value, next) => .ok (f value, next) := by
  simp only [Functor.map, StateT.map]
  cases g ctx with
  | error error => rfl
  | ok result => cases result; rfl

theorem state_pure_run (value : α) (ctx : Context) :
    (pure value : S α) ctx = .ok (value, ctx) := rfl
theorem state_get_run (ctx : Context) : (get : S Context) ctx = .ok (ctx, ctx) := rfl
theorem state_set_run (ctx after : Context) :
    (set after : S PUnit) ctx = .ok (⟨⟩, after) := rfl
theorem state_modify_run (f : Context → Context) (ctx : Context) :
    (modify f : S PUnit) ctx = .ok (⟨⟩, f ctx) := rfl
theorem state_throw_run (error : String) (ctx : Context) :
    (throw error : S α) ctx = .error error := rfl

theorem liftBuild_run (action : Build α) (ctx : Context) :
    liftBuild action ctx = match action ctx.builder with
      | .error error => .error error
      | .ok (value, builder) => .ok (value, {ctx with builder := builder}) := by
  simp only [liftBuild, state_bind_run, state_map_run, state_pure_run, state_get_run,
    state_set_run, state_throw_run]
  cases action ctx.builder with
  | error error => rfl
  | ok result => cases result; rfl

/-- The exact production reference branch, including every width check and
    the real HashMap insertion after successful recursive lowering. -/
theorem lowerWordWith_ref_run (input : String → S Bus) (fuel width id : Nat) (ctx : Context) :
    lowerWordWith input (fuel + 1) (.ref width id) ctx =
      match ctx.words[id]? with
      | none => .error "invalid word-IR reference"
      | some node =>
        if node.width ≠ width then .error "word-IR width mismatch"
        else match ctx.lowered[id]? with
          | some bus =>
            if bus.width ≠ width then .error "word-IR cached bus width mismatch"
            else .ok (bus, ctx)
          | none => match lowerWordWith input fuel node.expr ctx with
            | .error error => .error error
            | .ok (bus, after) =>
              if bus.width ≠ width then .error "word-IR lowered bus width mismatch"
              else .ok (bus, {after with lowered := after.lowered.insert id bus}) := by
  rw [lowerWordWith]
  simp only [state_bind_run, state_map_run, state_pure_run, state_get_run,
    state_modify_run, state_throw_run]
  cases hn : ctx.words[id]? with
  | none => rfl
  | some node =>
    by_cases hw : node.width = width
    · simp only [hw, ne_eq, not_true_eq_false, if_false]
      cases hc : ctx.lowered[id]? with
      | some bus =>
        by_cases hb : bus.width = width <;>
          simp [hb, hc, state_bind_run, state_map_run, state_get_run,
            state_pure_run, state_throw_run]
      | none =>
        cases hr : lowerWordWith input fuel node.expr ctx with
        | error error =>
          simp [hc, hr, state_bind_run, state_map_run, state_get_run,
            state_pure_run, state_throw_run]
        | ok result =>
          rcases result with ⟨bus, after⟩
          by_cases hb : bus.width = width <;>
            simp [hb, hc, hr, state_bind_run, state_map_run, state_get_run,
              state_pure_run, state_throw_run, state_modify_run]
    · simp only [hw, ne_eq, not_false_eq_true, if_true]
      simp [state_bind_run, state_throw_run]

theorem lowerWordWith_ref_hit (input : String → S Bus) (fuel width id : Nat)
    {ctx : Context} {node : WordIR.Word} {bus : Bus}
    (hn : ctx.words[id]? = some node) (hw : node.width = width)
    (hc : ctx.lowered[id]? = some bus) (hb : bus.width = width) :
    lowerWordWith input (fuel + 1) (.ref width id) ctx = .ok (bus, ctx) := by
  rw [lowerWordWith_ref_run]
  simp [hn, hw, hc, hb]

theorem lowerWordWith_ref_miss (input : String → S Bus) (fuel width id : Nat)
    {before after : Context} {node : WordIR.Word} {bus : Bus}
    (hn : before.words[id]? = some node) (hw : node.width = width)
    (hc : before.lowered[id]? = none)
    (run : lowerWordWith input fuel node.expr before = .ok (bus, after))
    (hb : bus.width = width) :
    lowerWordWith input (fuel + 1) (.ref width id) before =
      .ok (bus, {after with lowered := after.lowered.insert id bus}) := by
  rw [lowerWordWith_ref_run]
  simp [hn, hw, hc, run, hb]

/-- A cache hit in the actual production implementation is a typed, in-range
    bus with the corresponding Word IR reference's value. -/
theorem lowerWordWith_ref_hit_correct (input : String → S Bus) (fuel width id : Nat)
    {inputs states : Array Bool} {env : InputEnv} {refs : RefEnv}
    {ctx : Context} {node : WordIR.Word} {bus : Bus}
    (h : CacheGood inputs states env refs ctx) (hr : RefsConsistent ctx.words env refs)
    (hn : ctx.words[id]? = some node) (hw : node.width = width)
    (hc : ctx.lowered[id]? = some bus) :
    lowerWordWith input (fuel + 1) (.ref width id) ctx = .ok (bus, ctx) ∧
      BusDenotes inputs states ctx width bus (refs width id) := by
  have hb := h.hit hr hn hw hc
  exact ⟨lowerWordWith_ref_hit input fuel width id hn hw hc hb.width_eq, hb⟩

/-- Decompose an actual successful reference execution into a checked cache hit
    or a successful recursive miss followed by the actual cache insertion. -/
theorem lowerWordWith_ref_success (input : String → S Bus) (fuel width id : Nat)
    {before after : Context} {bus : Bus}
    (run : lowerWordWith input (fuel + 1) (.ref width id) before = .ok (bus, after)) :
    ∃ node : WordIR.Word, before.words[id]? = some node ∧ node.width = width ∧ bus.width = width ∧
      ((before.lowered[id]? = some bus ∧ after = before) ∨
        ∃ mid : Context, before.lowered[id]? = none ∧
          lowerWordWith input fuel node.expr before = .ok (bus, mid) ∧
          after = {mid with lowered := mid.lowered.insert id bus}) := by
  rw [lowerWordWith_ref_run] at run
  cases hn : before.words[id]? with
  | none => simp [hn] at run
  | some node =>
    rw [hn] at run
    by_cases hw : node.width = width
    · simp only [hw, ne_eq, not_true_eq_false, if_false] at run
      cases hc : before.lowered[id]? with
      | some cached =>
        rw [hc] at run
        by_cases hb : cached.width = width
        · simp only [hb, not_true_eq_false, if_false] at run
          cases run
          exact ⟨node, rfl, hw, hb, Or.inl ⟨rfl, rfl⟩⟩
        · simp [hb] at run
      | none =>
        rw [hc] at run
        cases hr : lowerWordWith input fuel node.expr before with
        | error error => simp [hr] at run
        | ok result =>
          rcases result with ⟨out, mid⟩
          rw [hr] at run
          by_cases hb : out.width = width
          · simp only [hb, not_true_eq_false, if_false] at run
            cases run
            exact ⟨node, rfl, hw, hb, Or.inr ⟨mid, rfl, hr, rfl⟩⟩
          · simp [hb] at run
    · simp [hw] at run

end LeanEDA.LoweringCacheProofs
