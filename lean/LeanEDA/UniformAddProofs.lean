import LeanEDA.ResolverProofs
import LeanEDA.NormalizePublishProofs

/-!
# Source meaning of uniform-width unsigned additions

This module connects the actual production type inference and normalization to
an independent source-expression semantics. The supported source fragment is
identifiers, explicitly sized unsigned literals, and binary addition. The
proof is generic in the width, expression, values, cache contents and recursion
budget. It is not a finite input check or an assumption that normalization is
already correct.
-/
namespace LeanEDA.UniformAddProofs

open Synth Elab Backend LoweringCacheProofs WordDagSemantics LoweringProofs
open ContextExtensionProofs DynamicLoweringProofs ResolverProofs NormalizePublishProofs

set_option maxRecDepth 10000
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

inductive SourceExpr where
  | ident (name : String)
  | literal (value : Nat)
  | add (left right : SourceExpr)
  deriving Repr

def SourceExpr.rtl (width : Nat) : SourceExpr → RTL.Expr
  | .ident name => .ident name
  | .literal value => .lit value (some width)
  | .add a b => .binary "+" (a.rtl width) (b.rtl width)

def SourceExpr.eval (width : Nat) (env : InputEnv) : SourceExpr → BitVec width
  | .ident name => env width name
  | .literal value => BitVec.ofNat width value
  | .add a b => a.eval width env + b.eval width env

theorem SourceExpr.rtl_injective (width : Nat) : Function.Injective (SourceExpr.rtl width) := by
  intro a b h
  induction a generalizing b with
  | ident name =>
    cases b <;> simp only [SourceExpr.rtl] at h
    · exact congrArg SourceExpr.ident (RTL.Expr.ident.inj h)
    · cases h
    · cases h
  | literal value =>
    cases b <;> simp only [SourceExpr.rtl] at h
    · cases h
    · exact congrArg SourceExpr.literal (RTL.Expr.lit.inj h).1
    · cases h
  | add a b iha ihb =>
    cases b <;> simp only [SourceExpr.rtl] at h
    · cases h
    · cases h
    · obtain ⟨_,ha,hb⟩ := RTL.Expr.binary.inj h
      exact congrArg₂ SourceExpr.add (iha ha) (ihb hb)

/-- Every existing declaration in this source fragment has the same unsigned type.
An absent declaration still fails the actual production lookup. -/
def UniformDeclarations (width : Nat) (decls : Std.HashMap String Signal) : Prop :=
  ∀ (name : String) (declaration : Signal), decls[name]? = some declaration →
    declaration.width = width ∧ declaration.signed = false

def TypeCacheGood (width : Nat) (cache : Std.HashMap RTL.Expr WordIR.Ty) : Prop :=
  ∀ (expr : RTL.Expr) (ty : WordIR.Ty), cache[expr]? = some ty → ty = ⟨width,false⟩

def InferFrame (before after : Context) : Prop :=
  after = {before with typeCache := after.typeCache}

theorem InferFrame.refl (ctx : Context) : InferFrame ctx ctx := by rfl

theorem InferFrame.trans {a b c : Context} (ab : InferFrame a b)
    (bc : InferFrame b c) : InferFrame a c := by
  unfold InferFrame at *
  rw [bc, ab]

theorem InferFrame.declarations {before after : Context} (h : InferFrame before after) :
    after.declarations = before.declarations := by rw [h]

theorem TypeCacheGood.empty (width : Nat) : TypeCacheGood width {} := by
  intro expr ty h
  simp at h

section Lawful

theorem TypeCacheGood.insert {width : Nat} {cache : Std.HashMap RTL.Expr WordIR.Ty}
    (h : TypeCacheGood width cache) (expr : RTL.Expr) :
    TypeCacheGood width (cache.insert expr ⟨width,false⟩) := by
  intro query ty ht
  by_cases he : expr = query
  · subst query
    simp only [Std.HashMap.getElem?_insert_self] at ht
    cases ht
    rfl
  · have old : cache[query]? = some ty := by
      simpa only [Std.HashMap.getElem?_insert, beq_iff_eq, he, if_false] using ht
    exact h query ty old

/-- Successful type inference has no effect on any other context field. -/
structure Inferred (width : Nat) (before after : Context) (ty : WordIR.Ty) : Prop where
  type_eq : ty = ⟨width,false⟩
  frame : InferFrame before after
  cache : TypeCacheGood width after.typeCache

theorem inferWith_hit (fuel : Nat) (expr : RTL.Expr) (before : Context)
    (ty : WordIR.Ty) (h : before.typeCache[expr]? = some ty) :
    inferWith (fuel+1) expr before = .ok (ty,before) := by
  simp only [inferWith,state_bind_run,state_get_run,h,state_pure_run]

theorem inferWith_miss_success (fuel : Nat) (expr : RTL.Expr)
    {before after : Context} {ty : WordIR.Ty}
    (hm : before.typeCache[expr]? = none)
    (run : inferWith (fuel+1) expr before = .ok (ty,after)) :
    ∃ mid, inferRawWith (inferWith fuel) expr before = .ok (ty,mid) ∧
      after = {mid with typeCache := mid.typeCache.insert expr ty} := by
  simp only [inferWith,state_bind_run,state_get_run,hm,state_pure_run] at run
  cases hr : inferRawWith (inferWith fuel) expr before with
  | error error => simp [hr] at run
  | ok result =>
    rcases result with ⟨value,mid⟩
    rw [hr] at run
    dsimp only at run
    simp only [bounded,state_bind_run,state_pure_run,state_modify_run,state_map_run] at run
    by_cases h : (value.width == 0 || decide (value.width > 4096)) = true
    · simp [h,state_bind_run,state_throw_run] at run
    · simp only [h,if_false,state_bind_run,state_pure_run] at run
      cases run
      exact ⟨mid,rfl,rfl⟩

theorem inferWith_source (width fuel : Nat) (expr : SourceExpr)
    {before after : Context} {ty : WordIR.Ty}
    (hd : UniformDeclarations width before.declarations)
    (hc : TypeCacheGood width before.typeCache)
    (run : inferWith fuel (expr.rtl width) before = .ok (ty,after)) :
    Inferred width before after ty := by
  induction fuel generalizing expr before after ty with
  | zero => simp only [inferWith,state_throw_run] at run; contradiction
  | succ fuel ih =>
    cases hm : before.typeCache[expr.rtl width]? with
    | some cached =>
      rw [inferWith_hit fuel _ before cached hm] at run
      cases run
      exact ⟨hc _ _ hm,InferFrame.refl _,hc⟩
    | none =>
      obtain ⟨mid,hr,rfl⟩ := inferWith_miss_success fuel _ hm run
      have raw : Inferred width before mid ty := by
        cases expr with
        | ident name =>
          simp only [SourceExpr.rtl,inferRawWith,decl,state_bind_run,state_get_run] at hr
          cases hl : before.declarations[name]? with
          | none => simp [hl,state_throw_run] at hr
          | some declaration =>
            simp only [hl,state_pure_run] at hr
            cases hr
            obtain ⟨hw,hs⟩ := hd _ _ hl
            exact ⟨by simp [hw,hs],InferFrame.refl _,hc⟩
        | literal value =>
          simp only [SourceExpr.rtl,inferRawWith,Option.getD_some,Option.isNone_some,
            state_pure_run] at hr
          cases hr
          exact ⟨rfl,InferFrame.refl _,hc⟩
        | add a b =>
          change (do
            let a ← inferWith fuel (a.rtl width)
            let b ← inferWith fuel (b.rtl width)
            pure (⟨max a.width b.width,a.signed && b.signed⟩ : WordIR.Ty)) before = .ok (ty,mid) at hr
          obtain ⟨ta,ca,ha,hrest⟩ := bind_success (inferWith fuel (a.rtl width)) _ hr
          have pa := ih a hd hc ha
          obtain ⟨tb,cb,hb,hfinal⟩ := bind_success (inferWith fuel (b.rtl width)) _ hrest
          have pb := ih b (by rw [pa.frame.declarations]; exact hd) pa.cache hb
          change Except.ok ((⟨max ta.width tb.width,ta.signed && tb.signed⟩ : WordIR.Ty),cb) = .ok (ty,mid) at hfinal
          cases hfinal
          exact ⟨by simp [pa.type_eq,pb.type_eq],pa.frame.trans pb.frame,pb.cache⟩
      refine ⟨raw.type_eq,raw.frame.trans ?_,?_⟩
      · rfl
      · rw [raw.type_eq]
        exact raw.cache.insert _

/-- Only normalization metadata and the appended word table may change. -/
structure NormFrame (before after : Context) : Prop where
  source : SourceFrame before after
  builder : after.builder = before.builder
  values : after.values = before.values
  lowered : after.lowered = before.lowered
  visiting : after.visiting = before.visiting
  words : WordPrefix before.words after.words

theorem NormFrame.refl (ctx : Context) : NormFrame ctx ctx :=
  ⟨SourceFrame.refl _,rfl,rfl,rfl,rfl,WordPrefix.refl _⟩

theorem NormFrame.trans {a b c : Context} (ab : NormFrame a b)
    (bc : NormFrame b c) : NormFrame a c :=
  ⟨ab.source.trans bc.source,bc.builder.trans ab.builder,
    bc.values.trans ab.values,bc.lowered.trans ab.lowered,
    bc.visiting.trans ab.visiting,ab.words.trans bc.words⟩

theorem NormFrame.prefix {before after : Context} (h : NormFrame before after) :
    ContextPrefix before after := ⟨by rw [h.builder]; exact DagProofs.Prefix.refl _,h.words⟩

theorem InferFrame.toNorm {before after : Context} (h : InferFrame before after) :
    NormFrame before after := by
  rw [h]
  exact ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,WordPrefix.refl _⟩

structure WordMeaning (width : Nat) (env : InputEnv) (words : Array WordIR.Word)
    (value : BitVec width) (word : WordIR.Word) : Prop where
  width_eq : word.width = width
  unsigned : word.signed = false
  scope : RefsBelow words.size word.expr
  value_eq : BitVec.ofNat width (word.expr.eval env (wordRefs env words)).toNat = value

theorem WordMeaning.of_prefix {width : Nat} {env : InputEnv}
    {before after : Array WordIR.Word} {value : BitVec width} {word : WordIR.Word}
    (h : WordMeaning width env before value word) (p : WordPrefix before after) :
    WordMeaning width env after value word := by
  refine ⟨h.width_eq,h.unsigned,h.scope.mono word.expr p.size_le,?_⟩
  rw [eval_of_wordPrefix env p word.expr h.scope]
  exact h.value_eq

/-- Semantic memo validity is specific to source keys, not merely bus widths. -/
def MemoSemantic (width : Nat) (env : InputEnv) (ctx : Context) : Prop :=
  ∀ (expr : SourceExpr) (sign : Option Bool) (word : WordIR.Word),
    ctx.wordCache[(expr.rtl width,width,sign)]? = some word →
    WordMeaning width env ctx.words (expr.eval width env) word

structure NormInv (width : Nat) (env : InputEnv) (ctx : Context) : Prop where
  types : TypeCacheGood width ctx.typeCache
  memo : MemoSemantic width env ctx

theorem NormInv.empty (width : Nat) (env : InputEnv) (ctx : Context)
    (ht : ctx.typeCache = {}) (hm : ctx.wordCache = {}) : NormInv width env ctx := by
  refine ⟨?_,?_⟩
  · rw [ht]
    exact TypeCacheGood.empty width
  · intro expr sign word h
    rw [hm] at h
    simp at h

theorem NormInv.afterInfer {width : Nat} {env : InputEnv} {before after : Context}
    {ty : WordIR.Ty} (h : NormInv width env before)
    (result : Inferred width before after ty) : NormInv width env after := by
  refine ⟨result.cache,?_⟩
  rw [result.frame]
  exact h.memo

theorem NormFrame.published (ctx : Context) (key : WordKey) (raw : WordIR.Word) :
    NormFrame ctx (publishedContext ctx key raw) :=
  ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,WordPrefix.push _ _⟩

theorem WordMeaning.published {width : Nat} {env : InputEnv} {ctx : Context}
    {value : BitVec width} {raw : WordIR.Word}
    (h : WordMeaning width env ctx.words value raw) (key : WordKey) :
    WordMeaning width env (publishedContext ctx key raw).words value (publishedWord ctx raw) := by
  refine ⟨h.width_eq,h.unsigned,pushed_ref_below _ _,?_⟩
  rw [published_value]
  exact h.value_eq

theorem NormInv.publish {width : Nat} {env : InputEnv} {ctx : Context}
    (h : NormInv width env ctx) (expr : SourceExpr) (sign : Option Bool)
    (raw : WordIR.Word) (hm : WordMeaning width env ctx.words (expr.eval width env) raw) :
    NormInv width env (publishedContext ctx (expr.rtl width,width,sign) raw) := by
  refine ⟨h.types,?_⟩
  intro query querySign word hlookup
  change (ctx.wordCache.insert (expr.rtl width,width,sign) (publishedWord ctx raw))[(query.rtl width,width,querySign)]? = some word at hlookup
  by_cases he : (expr.rtl width,width,sign) = (query.rtl width,width,querySign)
  · have hexpr : expr = query := SourceExpr.rtl_injective width (congrArg Prod.fst he)
    subst query
    rw [he] at hlookup
    simp only [Std.HashMap.getElem?_insert_self] at hlookup
    cases hlookup
    exact hm.published _
  · have old : ctx.wordCache[(query.rtl width,width,querySign)]? = some word := by
      simpa only [Std.HashMap.getElem?_insert, beq_iff_eq, he, if_false] using hlookup
    exact (h.memo query querySign word old).of_prefix (WordPrefix.push _ _)

structure NormalizedSource (width : Nat) (env : InputEnv) (before after : Context)
    (expr : SourceExpr) (word : WordIR.Word) : Prop where
  inv : NormInv width env after
  frame : NormFrame before after
  topological : Topological after.words
  meaning : WordMeaning width env after.words (expr.eval width env) word

theorem NormalizedSource.publish {width : Nat} {env : InputEnv} {before after : Context}
    {expr : SourceExpr} {raw : WordIR.Word} (h : NormalizedSource width env before after expr raw)
    (sign : Option Bool) :
    NormalizedSource width env before
      (publishedContext after (expr.rtl width,width,sign) raw) expr (publishedWord after raw) := by
  refine ⟨h.inv.publish expr sign raw h.meaning,
    h.frame.trans (NormFrame.published _ _ _),
    h.topological.push raw h.meaning.scope,h.meaning.published _⟩


theorem bounded_success (width : Nat) {before after : Context} {result : Nat}
    (run : bounded width before = .ok (result,after)) : result = width ∧ after = before := by
  unfold bounded at run
  by_cases h : (width == 0 || decide (width > 4096)) = true
  · simp [h,state_bind_run,state_throw_run] at run
  · simp only [h,if_false,state_bind_run,state_pure_run] at run
    cases run
    exact ⟨rfl,rfl⟩

/-- Actual normalization of the source fragment preserves its independent value,
including memo hits and all Word DAG publication steps. -/
theorem normalizeWith_source (width fuel : Nat) (env : InputEnv)
    (expr : SourceExpr) (sign : Option Bool)
    {before after : Context} {word : WordIR.Word}
    (hd : UniformDeclarations width before.declarations)
    (inv : NormInv width env before) (ht : Topological before.words)
    (run : normalizeWith fuel (expr.rtl width) width sign before = .ok (word,after)) :
    NormalizedSource width env before after expr word := by
  induction fuel generalizing expr sign before after word with
  | zero => simp only [normalizeWith_zero] at run; contradiction
  | succ fuel ih =>
    cases hm : before.wordCache[(expr.rtl width,width,sign)]? with
    | some cached =>
      rw [normalizeWith_hit fuel _ _ _ hm] at run
      cases run
      exact ⟨inv,NormFrame.refl _,ht,inv.memo expr sign _ hm⟩
    | none =>
      rw [normalizeWith_run,hm] at run
      cases hr : normalizeRawWith (fun e w s => normalizeWith fuel e w s)
          (expr.rtl width) width sign before with
      | error error => simp [hr] at run
      | ok pair =>
        rcases pair with ⟨raw,mid⟩
        rw [hr] at run
        dsimp only at run
        rw [internWord_run] at run
        cases run
        have result : NormalizedSource width env before mid expr raw := by
          rw [normalizeRawWith] at hr
          obtain ⟨ty,typed,hi,rest⟩ := bind_success (infer (expr.rtl width)) _ hr
          have pt := inferWith_source width defaultNormalizeFuel expr hd inv.types hi
          rw [pt.type_eq] at rest
          obtain ⟨checkedWidth,checked,hb,branch⟩ := bind_success (bounded (max width width)) _ rest
          have bounds := bounded_success (max width width) hb
          have hw : checkedWidth = width := by simpa using bounds.1
          have hchecked : checked = typed := bounds.2
          subst checked
          rw [hw] at branch
          have invTyped := inv.afterInfer pt
          have topTyped : Topological typed.words := by rw [pt.frame]; exact ht
          have declTyped : UniformDeclarations width typed.declarations := by
            rw [pt.frame.declarations]
            exact hd
          cases expr with
          | ident name =>
            change Except.ok ((⟨width,false,.resize false (.input width name)⟩ : WordIR.Word),typed) =
              .ok (raw,mid) at branch
            cases branch
            refine ⟨invTyped,pt.frame.toNorm,topTyped,⟨rfl,rfl,True.intro,?_⟩⟩
            simp only [SourceExpr.eval,WordIR.Expr.eval,Bool.false_eq_true,if_false,
              Int.ofNat_eq_coe,BitVec.ofInt_natCast,BitVec.ofNat_toNat,BitVec.setWidth_eq]
          | literal value =>
            change Except.ok ((⟨width,false,.resize false (.const (BitVec.ofNat width value))⟩ : WordIR.Word),typed) =
              .ok (raw,mid) at branch
            cases branch
            refine ⟨invTyped,pt.frame.toNorm,topTyped,⟨rfl,rfl,True.intro,?_⟩⟩
            simp only [SourceExpr.eval,WordIR.Expr.eval,Bool.false_eq_true,if_false,
              Int.ofNat_eq_coe,BitVec.ofInt_natCast,BitVec.ofNat_toNat,BitVec.setWidth_eq]
          | add a b =>
            change (do
              let a ← normalizeWith fuel (a.rtl width) width (some false)
              let b ← normalizeWith fuel (b.rtl width) width (some false)
              pure (⟨width,false,.binary .add (.resize false a.expr) (.resize false b.expr)⟩ : WordIR.Word))
                typed = .ok (raw,mid) at branch
            obtain ⟨wa,ca,ha,restA⟩ := bind_success
              (normalizeWith fuel (a.rtl width) width (some false)) _ branch
            have pa := ih a (some false) declTyped invTyped topTyped ha
            obtain ⟨wb,cb,hb,restB⟩ := bind_success
              (normalizeWith fuel (b.rtl width) width (some false)) _ restA
            have pb := ih b (some false)
              (by rw [pa.frame.source.declarations]; exact declTyped)
              pa.inv pa.topological hb
            change Except.ok ((⟨width,false,.binary .add (.resize false wa.expr) (.resize false wb.expr)⟩ : WordIR.Word),cb) =
              .ok (raw,mid) at restB
            cases restB
            have ma := pa.meaning.of_prefix pb.frame.words
            refine ⟨pb.inv,pt.frame.toNorm.trans (pa.frame.trans pb.frame),pb.topological,
              ⟨rfl,rfl,⟨ma.scope,pb.meaning.scope⟩,?_⟩⟩
            have va := ma.value_eq
            have vb := pb.meaning.value_eq
            simp only [BitVec.ofNat_toNat] at va vb
            simp only [SourceExpr.eval,WordIR.Expr.eval,Bool.false_eq_true,if_false,
              Int.ofNat_eq_coe,BitVec.ofInt_natCast,BitVec.ofNat_toNat,BitVec.setWidth_eq]
            rw [va,vb]
        exact result.publish sign


/-- A source model describes the existing declaration/equation maps. Its values
are independent of generated circuits and satisfy the named source equations. -/
structure UniformDesign (width : Nat) (env : InputEnv) (world : Context) : Prop where
  declarations : UniformDeclarations width world.declarations
  equations : ∀ (name : String) (declaration : Signal) (equation : Equation),
    world.declarations[name]? = some declaration →
    world.equations[name]? = some equation → equation.clock.isSome = false →
    ∃ expr : SourceExpr, equation.rhs = expr.rtl width ∧
      expr.eval width env = env width name

theorem normInv_resolverClosed (width : Nat) (env : InputEnv) :
    ResolverClosed (NormInv width env) where
  builder _ _ h := ⟨h.types,h.memo⟩
  lowered _ _ h := ⟨h.types,h.memo⟩
  mark _ _ h := ⟨h.types,h.memo⟩
  publish _ _ _ h := ⟨h.types,h.memo⟩

/-- The real normalizer satisfies the lazy resolver's semantic contract for this
source fragment. No normalization-correctness oracle remains in this instance. -/
theorem uniform_normalizer_correct {width : Nat} {env : InputEnv} {world : Context}
    (model : UniformDesign width env world) (inputs states : Array Bool) :
    NormalizerCorrect (NormInv width env) inputs states env world
      (fun expr w => normalize expr w) := by
  intro name declaration equation before after word hd he hc hinv hadm frame run
  have hdWorld : world.declarations[name]? = some declaration := by
    rw [← frame.declarations]
    exact hd
  have heWorld : world.equations[name]? = some equation := by
    rw [← frame.equations]
    exact he
  obtain ⟨expr,hrhs,hvalue⟩ := model.equations name declaration equation hdWorld heWorld hc
  have hw : declaration.width = width := (model.declarations name declaration hdWorld).1
  rw [hrhs,hw] at run
  have result := normalizeWith_source width defaultNormalizeFuel env expr none
    (by rw [frame.declarations]; exact model.declarations) hadm hinv.topological run
  refine ⟨hinv.extend result.frame.prefix result.topological
      (by rw [result.frame.builder]; exact hinv.cache.builder)
      result.frame.lowered result.frame.values,
    result.inv,result.frame.prefix,result.frame.source,result.meaning.scope,?_⟩
  rw [hw]
  exact result.meaning.value_eq.trans hvalue

/-- A direct source-design resolver theorem, with all frontend contracts supplied
by the proved source-fragment normalizer. -/
theorem resolve_uniform_correct {width : Nat} {env : InputEnv} {world : Context}
    (model : UniformDesign width env world) (inputs states : Array Bool) :
    InputCorrect (NormInv width env) inputs states env world resolve :=
  resolve_correct (NormInv width env) (normInv_resolverClosed width env)
    inputs states env world (uniform_normalizer_correct model inputs states)


end Lawful
end LeanEDA.UniformAddProofs
