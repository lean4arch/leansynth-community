import LeanEDA.SourceSizing
import LeanEDA.UniformAddProofs
import LeanEDA.WordConstEvalProofs
import LeanEDA.WordRangeProofs

/-!
# Actual contextual source normalization

Source typing, contextual evaluation and the implementation have separate
definitions. These proofs connect actual inference, memoization, publication
and normalization for mixed-width signed/unsigned arithmetic and bitwise
operators, arithmetic and logical unary operators, all six comparisons,
logical operators, shifts, conditional expressions, sized and unsized literals,
sign casts, typed conversions with sized or unsized literal widths, and the
elaborator's explicit width barrier.
It also covers all seven reductions, arbitrary flat and nested concatenations,
replication, static slices and bit selections, and arbitrary signed/unsigned
source-expression bit indices. Structural constants retain sized and unsized literal forms.
Success and cache invariants are explicit premises; parsing and elaboration
are not assumed proved here.
-/
namespace LeanEDA.ContextualNormalizeProofs

open Synth Elab Backend LoweringCacheProofs WordDagSemantics LoweringProofs
open ContextExtensionProofs DynamicLoweringProofs ResolverProofs NormalizePublishProofs
open SourceSizing
open UniformAddProofs (InferFrame NormFrame inferWith_hit inferWith_miss_success bounded_success)

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

/-- Existing signal declarations agree with the independent source type environment. -/
def DeclarationsAgree (types : TypeEnv) (decls : Std.HashMap String Signal) : Prop :=
  ∀ name declaration, decls[name]? = some declaration →
    (⟨declaration.width,declaration.signed⟩ : WordIR.Ty) = types name

/-- Only source-fragment keys are constrained; unrelated type-cache entries may exist. -/
def TypeCacheGood (types : TypeEnv) (cache : Std.HashMap RTL.Expr WordIR.Ty) : Prop :=
  ∀ (expr : SourceExpr) (ty : WordIR.Ty), cache[expr.rtl]? = some ty → ty = expr.ty types

theorem TypeCacheGood.empty (types : TypeEnv) : TypeCacheGood types {} := by
  intro expr ty h
  simp at h

theorem TypeCacheGood.insert {types : TypeEnv} {cache : Std.HashMap RTL.Expr WordIR.Ty}
    (h : TypeCacheGood types cache) (expr : SourceExpr) :
    TypeCacheGood types (cache.insert expr.rtl (expr.ty types)) := by
  intro query ty ht
  by_cases he : expr.rtl = query.rtl
  · have eq := SourceExpr.rtl_injective he
    subst query
    simp only [Std.HashMap.getElem?_insert_self] at ht
    cases ht
    rfl
  · have old : cache[query.rtl]? = some ty := by
      simpa only [Std.HashMap.getElem?_insert, beq_iff_eq, he, if_false] using ht
    exact h query ty old

structure Inferred (types : TypeEnv) (expr : SourceExpr)
    (before after : Context) (ty : WordIR.Ty) : Prop where
  type_eq : ty = expr.ty types
  frame : InferFrame before after
  cache : TypeCacheGood types after.typeCache

/-- Canonical literal evaluation changes no state and returns its independently
specified truncated natural value. The actual width guard remains in the run. -/
theorem sourceConst_success (constant : SourceConst)
    {before after : Context} {value : Nat}
    (run : fromExcept (constNat constant.rtl) before = .ok (value,after)) :
    value = constant.eval ∧ after = before := by
  simp only [SourceConst.rtl,constNat] at run
  split at run
  · change Except.error _ = Except.ok (value,after) at run
    contradiction
  · change Except.ok (constant.eval,before) = .ok (value,after) at run
    cases run
    exact ⟨rfl,rfl⟩

/-- A sized conversion-width literal is first truncated at its own width and
then checked as a conversion width. Both production checks leave state intact.
This follows the actual kernel-visible literal branch of `castWidth`. -/
theorem castWidth_sized_success (value literalWidth : Nat)
    {before after : Context} {width : Nat}
    (run : castWidth (.lit value (some literalWidth)) before = .ok (width,after)) :
    width = (SourceConst.mk value (some literalWidth)).eval ∧ after = before := by
  change (do
    let n ← fromExcept (constNat (.lit value (some literalWidth)))
    bounded n) before = .ok (width,after) at run
  obtain ⟨n,mid,hl,hb⟩ := bind_success
    (fromExcept (constNat (.lit value (some literalWidth)))) _ run
  have literal := sourceConst_success (SourceConst.mk value (some literalWidth)) hl
  rw [literal.1,literal.2] at hb
  exact bounded_success _ hb

/-- The actual left-to-right concatenation type fold threads the source-cache
invariant through every child. -/
theorem inferConcatWith_source (types : TypeEnv) (recur : RTL.Expr → S WordIR.Ty)
    (correct : ∀ (expr : SourceExpr) {before after : Context} {ty : WordIR.Ty},
      DeclarationsAgree types before.declarations → TypeCacheGood types before.typeCache →
      recur expr.rtl before = .ok (ty,after) → Inferred types expr before after ty)
    (xs : List SourceExpr) (initialWidth : Nat)
    {before after : Context} {width : Nat}
    (hd : DeclarationsAgree types before.declarations)
    (hc : TypeCacheGood types before.typeCache)
    (run : inferConcatWith recur (xs.map SourceExpr.rtl) initialWidth before = .ok (width,after)) :
    width = initialWidth + (xs.map (fun e => (e.ty types).width)).sum ∧
      InferFrame before after ∧ TypeCacheGood types after.typeCache := by
  induction xs generalizing initialWidth before after width with
  | nil =>
    change Except.ok (initialWidth,before) = .ok (width,after) at run
    cases run
    exact ⟨by simp,InferFrame.refl _,hc⟩
  | cons a rest ih =>
    change (do
      let ty ← recur a.rtl
      inferConcatWith recur (rest.map SourceExpr.rtl) (initialWidth + ty.width))
        before = .ok (width,after) at run
    obtain ⟨ty,mid,ha,hr⟩ := bind_success (recur a.rtl) _ run
    have pa := correct a hd hc ha
    have pr := ih (initialWidth + ty.width)
      (by rw [pa.frame.declarations]; exact hd) pa.cache hr
    refine ⟨?_,pa.frame.trans pr.2.1,pr.2.2⟩
    simpa [pa.type_eq,Nat.add_assoc] using pr.1

/-- The actual total inference function returns the independently specified source type. -/
theorem inferWith_source (types : TypeEnv) (fuel : Nat) (expr : SourceExpr)
    {before after : Context} {ty : WordIR.Ty}
    (hd : DeclarationsAgree types before.declarations)
    (hc : TypeCacheGood types before.typeCache)
    (run : inferWith fuel expr.rtl before = .ok (ty,after)) :
    Inferred types expr before after ty := by
  induction fuel generalizing expr before after ty with
  | zero => simp only [inferWith,state_throw_run] at run; contradiction
  | succ fuel ih =>
    cases hm : before.typeCache[expr.rtl]? with
    | some cached =>
      rw [inferWith_hit fuel _ before cached hm] at run
      cases run
      exact ⟨hc _ _ hm,InferFrame.refl _,hc⟩
    | none =>
      obtain ⟨mid,hr,rfl⟩ := inferWith_miss_success fuel _ hm run
      have raw : Inferred types expr before mid ty := by
        cases expr with
        | ident name =>
          simp only [SourceExpr.rtl,inferRawWith,decl,state_bind_run,state_get_run] at hr
          cases hl : before.declarations[name]? with
          | none => simp [hl,state_throw_run] at hr
          | some declaration =>
            simp only [hl,state_pure_run] at hr
            cases hr
            exact ⟨hd _ _ hl,InferFrame.refl _,hc⟩
        | literal width value =>
          simp only [SourceExpr.rtl,inferRawWith,Option.getD_some,Option.isNone_some,
            state_pure_run] at hr
          cases hr
          exact ⟨rfl,InferFrame.refl _,hc⟩
        | cast width inner =>
          simp only [SourceExpr.rtl,inferRawWith,state_pure_run] at hr
          cases hr
          exact ⟨rfl,InferFrame.refl _,hc⟩
        | coerce width storedSign inner =>
          change (do
            let n ← bounded width
            pure (⟨n,storedSign⟩ : WordIR.Ty)) before = .ok (ty,mid) at hr
          obtain ⟨n,checked,hb,hfinal⟩ := bind_success (bounded width) _ hr
          have bounds := bounded_success width hb
          rw [bounds.1,bounds.2] at hfinal
          change Except.ok ((⟨width,storedSign⟩ : WordIR.Ty),before) = .ok (ty,mid) at hfinal
          cases hfinal
          exact ⟨rfl,InferFrame.refl _,hc⟩
        | coerceSized value literalWidth storedSign inner =>
          change (do
            let n ← castWidth (.lit value (some literalWidth))
            pure (⟨n,storedSign⟩ : WordIR.Ty)) before = .ok (ty,mid) at hr
          obtain ⟨n,checked,hb,hfinal⟩ := bind_success
            (castWidth (.lit value (some literalWidth))) _ hr
          have bounds := castWidth_sized_success value literalWidth hb
          rw [bounds.1,bounds.2] at hfinal
          change Except.ok ((⟨(SourceConst.mk value (some literalWidth)).eval,storedSign⟩ : WordIR.Ty),before) =
            .ok (ty,mid) at hfinal
          cases hfinal
          exact ⟨rfl,InferFrame.refl _,hc⟩
        | signed sign inner =>
          change (do
            let child ← inferWith fuel inner.rtl
            pure ({child with signed := sign} : WordIR.Ty)) before = .ok (ty,mid) at hr
          obtain ⟨child,ctx,hi,hfinal⟩ := bind_success (inferWith fuel inner.rtl) _ hr
          have pi := ih inner hd hc hi
          change Except.ok (({child with signed := sign} : WordIR.Ty),ctx) = .ok (ty,mid) at hfinal
          cases hfinal
          exact ⟨by simp [SourceExpr.ty,pi.type_eq],pi.frame,pi.cache⟩
        | unsized value =>
          change Except.ok ((⟨unsizedWidth value,true⟩ : WordIR.Ty),before) =
            .ok (ty,mid) at hr
          cases hr
          exact ⟨rfl,InferFrame.refl _,hc⟩
        | binary op a b =>
          have hr' : (do
            let a ← inferWith fuel a.rtl
            let b ← inferWith fuel b.rtl
            pure (⟨max a.width b.width,a.signed && b.signed⟩ : WordIR.Ty)) before = .ok (ty,mid) := by
            cases op <;> exact hr
          obtain ⟨ta,ca,ha,hrest⟩ := bind_success (inferWith fuel a.rtl) _ hr'
          have pa := ih a hd hc ha
          obtain ⟨tb,cb,hb,hfinal⟩ := bind_success (inferWith fuel b.rtl) _ hrest
          have pb := ih b (by rw [pa.frame.declarations]; exact hd) pa.cache hb
          change Except.ok ((⟨max ta.width tb.width,ta.signed && tb.signed⟩ : WordIR.Ty),cb) = .ok (ty,mid) at hfinal
          cases hfinal
          exact ⟨by simp [SourceExpr.ty,pa.type_eq,pb.type_eq],pa.frame.trans pb.frame,pb.cache⟩
        | xnor alternate a b =>
          have hr' : (do
            let a ← inferWith fuel a.rtl
            let b ← inferWith fuel b.rtl
            pure (⟨max a.width b.width,a.signed && b.signed⟩ : WordIR.Ty)) before = .ok (ty,mid) := by
            cases alternate <;> exact hr
          obtain ⟨ta,ca,ha,hrest⟩ := bind_success (inferWith fuel a.rtl) _ hr'
          have pa := ih a hd hc ha
          obtain ⟨tb,cb,hb,hfinal⟩ := bind_success (inferWith fuel b.rtl) _ hrest
          have pb := ih b (by rw [pa.frame.declarations]; exact hd) pa.cache hb
          change Except.ok ((⟨max ta.width tb.width,ta.signed && tb.signed⟩ : WordIR.Ty),cb) = .ok (ty,mid) at hfinal
          cases hfinal
          exact ⟨by simp [SourceExpr.ty,pa.type_eq,pb.type_eq],pa.frame.trans pb.frame,pb.cache⟩
        | unary op inner =>
          cases op with
          | lnot =>
            change Except.ok ((⟨1,false⟩ : WordIR.Ty),before) = .ok (ty,mid) at hr
            cases hr
            exact ⟨rfl,InferFrame.refl _,hc⟩
          | pos | neg | bnot =>
            have pi := ih inner hd hc hr
            exact ⟨pi.type_eq,pi.frame,pi.cache⟩
        | compare op a b =>
          have hr' : (Except.ok ((⟨1,false⟩ : WordIR.Ty),before) : Except String _) = .ok (ty,mid) := by
            cases op <;> exact hr
          cases hr'
          exact ⟨rfl,InferFrame.refl _,hc⟩
        | shift left arithmetic a b =>
          have hr' : (do let t ← inferWith fuel a.rtl; pure t) before = .ok (ty,mid) := by
            cases left <;> cases arithmetic <;> exact hr
          obtain ⟨ta,ca,ha,hfinal⟩ := bind_success (inferWith fuel a.rtl) _ hr'
          change Except.ok (ta,ca) = .ok (ty,mid) at hfinal
          cases hfinal
          have pa := ih a hd hc ha
          exact ⟨pa.type_eq,pa.frame,pa.cache⟩
        | mux condition a b =>
          change (do
            let a ← inferWith fuel a.rtl
            let b ← inferWith fuel b.rtl
            pure (⟨max a.width b.width,a.signed && b.signed⟩ : WordIR.Ty)) before = .ok (ty,mid) at hr
          obtain ⟨ta,ca,ha,hrest⟩ := bind_success (inferWith fuel a.rtl) _ hr
          have pa := ih a hd hc ha
          obtain ⟨tb,cb,hb,hfinal⟩ := bind_success (inferWith fuel b.rtl) _ hrest
          have pb := ih b (by rw [pa.frame.declarations]; exact hd) pa.cache hb
          change Except.ok ((⟨max ta.width tb.width,ta.signed && tb.signed⟩ : WordIR.Ty),cb) = .ok (ty,mid) at hfinal
          cases hfinal
          exact ⟨by simp [SourceExpr.ty,pa.type_eq,pb.type_eq],pa.frame.trans pb.frame,pb.cache⟩
        | logical isAnd a b =>
          have hr' : (Except.ok ((⟨1,false⟩ : WordIR.Ty),before) : Except String _) = .ok (ty,mid) := by
            cases isAnd <;> exact hr
          cases hr'
          exact ⟨rfl,InferFrame.refl _,hc⟩
        | reduce op inner =>
          have hr' : (Except.ok ((⟨1,false⟩ : WordIR.Ty),before) : Except String _) = .ok (ty,mid) := by
            cases op <;> exact hr
          cases hr'
          exact ⟨rfl,InferFrame.refl _,hc⟩
        | concat xs =>
          simp only [SourceExpr.rtl,SourceExpr.rtlList_eq_map,inferRawWith,List.toList_toArray] at hr
          change (do
            let width ← inferConcatWith (inferWith fuel) (xs.map SourceExpr.rtl) 0
            pure (⟨width,false⟩ : WordIR.Ty)) before = .ok (ty,mid) at hr
          obtain ⟨width,ctx,hi,hfinal⟩ := bind_success
            (inferConcatWith (inferWith fuel) (xs.map SourceExpr.rtl) 0) _ hr
          have pi := inferConcatWith_source types (inferWith fuel) ih xs 0 hd hc hi
          change Except.ok ((⟨width,false⟩ : WordIR.Ty),ctx) = .ok (ty,mid) at hfinal
          cases hfinal
          exact ⟨by simp [SourceExpr.ty,pi.1],pi.2.1,pi.2.2⟩
        | replicate count inner =>
          change (do
            let n ← fromExcept (constNat count.rtl)
            let child ← inferWith fuel inner.rtl
            pure (⟨n*child.width,false⟩ : WordIR.Ty)) before = .ok (ty,mid) at hr
          obtain ⟨n,checked,hcst,rest⟩ := bind_success (fromExcept (constNat count.rtl)) _ hr
          have pcst := sourceConst_success count hcst
          rw [pcst.1,pcst.2] at rest
          obtain ⟨child,ctx,hi,hfinal⟩ := bind_success (inferWith fuel inner.rtl) _ rest
          have pi := ih inner hd hc hi
          change Except.ok ((⟨count.eval*child.width,false⟩ : WordIR.Ty),ctx) = .ok (ty,mid) at hfinal
          cases hfinal
          exact ⟨by simp [SourceExpr.ty,pi.type_eq],pi.frame,pi.cache⟩
        | indexExpr inner index =>
          change Except.ok ((⟨1,false⟩ : WordIR.Ty),before) = .ok (ty,mid) at hr
          cases hr
          exact ⟨rfl,InferFrame.refl _,hc⟩
        | slice inner high low =>
          change (do
            let h ← fromExcept (constNat high.rtl)
            let l ← fromExcept (constNat low.rtl)
            let child ← inferWith fuel inner.rtl
            if h < l || h >= child.width then throw "reversed or out-of-bounds part select"
            pure (⟨h-l+1,false⟩ : WordIR.Ty)) before = .ok (ty,mid) at hr
          obtain ⟨highValue,highCtx,hh,restH⟩ := bind_success (fromExcept (constNat high.rtl)) _ hr
          have ph := sourceConst_success high hh
          rw [ph.1,ph.2] at restH
          obtain ⟨lowValue,lowCtx,hl,restL⟩ := bind_success (fromExcept (constNat low.rtl)) _ restH
          have pl := sourceConst_success low hl
          rw [pl.1,pl.2] at restL
          obtain ⟨child,ctx,hi,hfinal⟩ := bind_success (inferWith fuel inner.rtl) _ restL
          have pi := ih inner hd hc hi
          split at hfinal
          · simp [state_bind_run,state_map_run,state_throw_run] at hfinal
          · change Except.ok ((⟨high.eval-low.eval+1,false⟩ : WordIR.Ty),ctx) = .ok (ty,mid) at hfinal
            cases hfinal
            exact ⟨rfl,pi.frame,pi.cache⟩
      refine ⟨raw.type_eq,raw.frame.trans ?_,?_⟩
      · rfl
      · rw [raw.type_eq]
        exact raw.cache.insert _

structure WordMeaning (width : Nat) (sign : Bool) (env : InputEnv)
    (words : Array WordIR.Word) (value : BitVec width) (word : WordIR.Word) : Prop where
  width_eq : word.width = width
  sign_eq : word.signed = sign
  scope : RefsBelow words.size word.expr
  value_eq : BitVec.ofNat width (word.expr.eval env (wordRefs env words)).toNat = value

theorem WordMeaning.of_prefix {width : Nat} {sign : Bool} {env : InputEnv}
    {before after : Array WordIR.Word} {value : BitVec width} {word : WordIR.Word}
    (h : WordMeaning width sign env before value word) (p : WordPrefix before after) :
    WordMeaning width sign env after value word := by
  refine ⟨h.width_eq,h.sign_eq,h.scope.mono word.expr p.size_le,?_⟩
  rw [eval_of_wordPrefix env p word.expr h.scope]
  exact h.value_eq

/-- The numeric WordMeaning equality also justifies signed extension, because
the recorded source and generated widths are equal. -/
theorem WordMeaning.resize_eval {width : Nat} {sign : Bool} {env : InputEnv}
    {words : Array WordIR.Word} {value : BitVec width} {word : WordIR.Word}
    (h : WordMeaning width sign env words value word) (target : Nat) (extend : Bool) :
    (WordIR.Expr.resize extend word.expr : WordIR.Expr target).eval env (wordRefs env words) =
      SourceSizing.resize target extend value := by
  rcases word with ⟨n,s,expr⟩
  obtain ⟨hw,_,_,hv⟩ := h
  change n = width at hw
  subst n
  change BitVec.ofNat width (expr.eval env (wordRefs env words)).toNat = value at hv
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at hv
  simp only [WordIR.Expr.eval]
  rw [hv, ← SourceSizing.resize_eq_ofInt]

/-- Assignment truncation/zero extension of the generated word agrees with the
same operation on the independently evaluated source value. -/
theorem WordMeaning.assigned {width : Nat} {sign : Bool} {env : InputEnv}
    {words : Array WordIR.Word} {value : BitVec width} {word : WordIR.Word}
    (h : WordMeaning width sign env words value word) (target : Nat) :
    BitVec.ofNat target (word.expr.eval env (wordRefs env words)).toNat =
      value.setWidth target := by
  rcases word with ⟨n,s,expr⟩
  obtain ⟨hw,_,_,hv⟩ := h
  change n = width at hw
  subst n
  change BitVec.ofNat width (expr.eval env (wordRefs env words)).toNat = value at hv
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at hv
  simp only [BitVec.ofNat_toNat]
  exact congrArg (BitVec.setWidth target) hv

theorem eval_resize {source : Nat} (target : Nat) (extend : Bool)
    (expr : WordIR.Expr source) (env : InputEnv) (refs : RefEnv) :
    (WordIR.Expr.resize extend expr : WordIR.Expr target).eval env refs =
      SourceSizing.resize target extend (expr.eval env refs) := by
  exact (SourceSizing.resize_eq_ofInt target extend (expr.eval env refs)).symm

/-- A normalized word's native numeric value is equal even when its width
has not yet been substituted in a surrounding dependent expression. -/
theorem WordMeaning.toNat_eval {width : Nat} {sign : Bool} {env : InputEnv}
    {words : Array WordIR.Word} {value : BitVec width} {word : WordIR.Word}
    (h : WordMeaning width sign env words value word) :
    (word.expr.eval env (wordRefs env words)).toNat = value.toNat := by
  rcases word with ⟨n,s,expr⟩
  obtain ⟨hw,_,_,hv⟩ := h
  change n = width at hw
  subst n
  change BitVec.ofNat width (expr.eval env (wordRefs env words)).toNat = value at hv
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at hv
  exact congrArg BitVec.toNat hv

theorem binary_expr_eval (op : WordIR.BinOp) (a b : WordIR.Expr width)
    (env : InputEnv) (refs : RefEnv) :
    (WordIR.Expr.binary op a b).eval env refs =
      evalBinary op (a.eval env refs) (b.eval env refs) := by
  cases op <;> rfl

/-- Arithmetic unary dispatch; the logical case is handled separately with
a self-determined operand, matching the source evaluation rule. -/
def arithmeticUnaryExpr (op : SourceUnary) (a : WordIR.Expr width) : WordIR.Expr width :=
  match op with
  | .pos => a
  | .neg => .unary .neg a
  | .bnot => .unary .bnot a
  | .lnot => .resize false (.unary .bnot (.reduce .any a))

theorem arithmeticUnaryExpr_scope (op : SourceUnary) (a : WordIR.Expr width)
    (ha : RefsBelow limit a) : RefsBelow limit (arithmeticUnaryExpr op a) := by
  cases op <;> exact ha

theorem arithmeticUnaryExpr_eval (op : SourceUnary) (hn : op ≠ .lnot)
    (a : WordIR.Expr width) (env : InputEnv) (refs : RefEnv) :
    (arithmeticUnaryExpr op a).eval env refs = evalUnary op (a.eval env refs) := by
  cases op <;> first | rfl | exact False.elim (hn rfl)

/-- The exact expression selected by production comparison dispatch. -/
def comparisonExpr (op : SourceCompare) (sign : Bool)
    (a b : WordIR.Expr width) : WordIR.Expr 1 :=
  match op with
  | .eq => .compare .eq sign a b
  | .ne => .unary .bnot (.compare .eq sign a b)
  | .lt => .compare .lt sign a b
  | .le => .unary .bnot (.compare .lt sign b a)
  | .gt => .compare .lt sign b a
  | .ge => .unary .bnot (.compare .lt sign a b)

theorem comparisonExpr_scope (op : SourceCompare) (sign : Bool)
    (a b : WordIR.Expr width) (ha : RefsBelow limit a) (hb : RefsBelow limit b) :
    RefsBelow limit (comparisonExpr op sign a b) := by
  cases op <;> first | exact ⟨ha,hb⟩ | exact ⟨hb,ha⟩

theorem comparisonExpr_eval (op : SourceCompare) (sign : Bool)
    (a b : WordIR.Expr width) (env : InputEnv) (refs : RefEnv) :
    (comparisonExpr op sign a b).eval env refs =
      boolBit (evalCompare sign op (a.eval env refs) (b.eval env refs)) := by
  cases op with
  | eq | lt | gt => rfl
  | ne =>
    change ~~~(boolBit ((a.eval env refs) == (b.eval env refs))) = _
    rw [boolBit_not]
    rfl
  | le | ge =>
    simp only [comparisonExpr,WordIR.Expr.eval]
    change ~~~(boolBit _) = _
    rw [boolBit_not]
    cases sign <;> simp only [evalCompare, Bool.false_eq_true, if_false, if_true, ← decide_not, not_lt]

/-- Reduction-to-truth agrees with the source's direct nonzero test. -/
theorem truth_expr_eval (a : WordIR.Expr width) (env : InputEnv) (refs : RefEnv) :
    (WordIR.Expr.reduce .any a).eval env refs = boolBit ((a.eval env refs).toNat != 0) := by
  simp only [WordIR.Expr.eval,WordIR.Expr.bitWidth,truth_bits]
  have hn : decide ((a.eval env refs).toNat ≠ 0) = ((a.eval env refs).toNat != 0) := by
    apply Bool.eq_iff_iff.mpr
    simp
  rw [hn]
  rfl

theorem WordMeaning.truth_eval {width : Nat} {sign : Bool} {env : InputEnv}
    {words : Array WordIR.Word} {value : BitVec width} {word : WordIR.Word}
    (h : WordMeaning width sign env words value word) :
    (WordIR.Expr.reduce .any word.expr).eval env (wordRefs env words) =
      boolBit (value.toNat != 0) := by
  rw [truth_expr_eval,h.toNat_eval]

/-- Left shifts ignore the arithmetic flag; arithmetic right shift uses the
same saturated signed division as the production Word evaluator. -/
theorem shift_expr_eval (left arithmetic sign : Bool)
    (a : WordIR.Expr width) (amount : WordIR.Expr amountWidth)
    (env : InputEnv) (refs : RefEnv) :
    (WordIR.Expr.shift left ((!left && arithmetic) && sign) a amount).eval env refs =
      evalShift left (arithmetic && sign) (a.eval env refs) (amount.eval env refs).toNat := by
  cases left <;> cases arithmetic <;> cases sign <;>
    first | rfl | exact (arithmetic_shift_eq_div _ _).symm

/-- The exact one-bit expression used by all seven reduction spellings. -/
def reductionExpr (op : SourceReduction) (a : WordIR.Expr width) : WordIR.Expr 1 :=
  match op with
  | .all => .reduce .all a
  | .any => .reduce .any a
  | .parity => .reduce .parity a
  | .nand => .unary .bnot (.reduce .all a)
  | .nor => .unary .bnot (.reduce .any a)
  | .xnor | .xnorAlt => .unary .bnot (.reduce .parity a)

theorem reductionExpr_scope (op : SourceReduction) (a : WordIR.Expr width)
    (ha : RefsBelow limit a) : RefsBelow limit (reductionExpr op a) := by
  cases op <;> exact ha

theorem reductionExpr_eval (op : SourceReduction) (a : WordIR.Expr width)
    (env : InputEnv) (refs : RefEnv) :
    (reductionExpr op a).eval env refs = boolBit (evalReduction op (a.eval env refs)) := by
  cases op with
  | all | any | parity => rfl
  | nand | nor | xnor | xnorAlt =>
    change ~~~(boolBit _) = _
    rw [boolBit_not]
    rfl

theorem WordMeaning.reduction_eval {width : Nat} {sign : Bool} {env : InputEnv}
    {words : Array WordIR.Word} {value : BitVec width} {word : WordIR.Word}
    (h : WordMeaning width sign env words value word) (op : SourceReduction) :
    (reductionExpr op word.expr).eval env (wordRefs env words) = boolBit (evalReduction op value) := by
  rcases word with ⟨n,s,expr⟩
  obtain ⟨hw,_,_,hv⟩ := h
  change n = width at hw
  subst n
  change BitVec.ofNat width (expr.eval env (wordRefs env words)).toNat = value at hv
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq] at hv
  rw [reductionExpr_eval,hv]

/-- Word extraction agrees with the library's bounded bitvector operation. -/
theorem extract_expr_eval (a : WordIR.Expr width) (offset length : Nat)
    (env : InputEnv) (refs : RefEnv) :
    (WordIR.Expr.extract offset a : WordIR.Expr length).eval env refs =
      (a.eval env refs).extractLsb' offset length := by
  apply BitVec.eq_of_toNat_eq
  simp [WordIR.Expr.eval,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]

theorem WordMeaning.extract_eval {width : Nat} {sign : Bool} {env : InputEnv}
    {words : Array WordIR.Word} {value : BitVec width} {word : WordIR.Word}
    (h : WordMeaning width sign env words value word) (offset length : Nat) :
    (WordIR.Expr.extract offset word.expr : WordIR.Expr length).eval env (wordRefs env words) =
      value.extractLsb' offset length := by
  rw [extract_expr_eval]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat,h.toNat_eval]

/-- Concatenation folds need no signedness relation between their components. -/
abbrev PackedMeaning (env : InputEnv) (words : Array WordIR.Word)
    (value : PackedValue) (word : WordIR.Word) : Prop :=
  WordMeaning value.1 word.signed env words value.2 word

theorem concatWord_meaning {env : InputEnv} {words : Array WordIR.Word}
    {hi lo : PackedValue} {a b : WordIR.Word}
    (ha : PackedMeaning env words hi a) (hb : PackedMeaning env words lo b) :
    PackedMeaning env words (concatValue hi lo) (concatWord a b) := by
  refine ⟨by simp [concatWord,concatValue,ha.width_eq,hb.width_eq],rfl,⟨ha.scope,hb.scope⟩,?_⟩
  change BitVec.ofNat (hi.1+lo.1)
    (BitVec.ofNat (a.width+b.width)
      ((a.expr.eval env (wordRefs env words)).toNat*2^b.width +
        (b.expr.eval env (wordRefs env words)).toNat)).toNat = _
  rw [ha.toNat_eval,hb.toNat_eval,ha.width_eq,hb.width_eq,← concatValue_toNat]
  simp only [concatValue,BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem repeatWordFrom_meaning {env : InputEnv} {words : Array WordIR.Word}
    {base acc : PackedValue} {b a : WordIR.Word}
    (hb : PackedMeaning env words base b) (ha : PackedMeaning env words acc a) (n : Nat) :
    PackedMeaning env words (repeatValueFrom base acc n) (repeatWordFrom b a n) := by
  induction n generalizing acc a with
  | zero => exact ha
  | succ n ih => exact ih (concatWord_meaning ha hb)

/-- The generated shift-and-mask dynamic selection, including signed-index rejection. -/
def dynamicIndexExpr (a index : WordIR.Word) : WordIR.Expr 1 :=
  let selected : WordIR.Expr 1 := .extract 0 (.shift false false a.expr index.expr)
  if index.signed then .mux (.extract (index.width-1) index.expr) (.const 0) selected
  else selected

theorem dynamicIndexExpr_scope (a index : WordIR.Word)
    (ha : RefsBelow limit a.expr) (hi : RefsBelow limit index.expr) :
    RefsBelow limit (dynamicIndexExpr a index) := by
  unfold dynamicIndexExpr
  split
  · exact ⟨hi,True.intro,⟨ha,hi⟩⟩
  · exact ⟨ha,hi⟩

theorem extract_one_nonzero (value : BitVec width) (offset : Nat) :
    ((value.extractLsb' offset 1).toNat != 0) = value.getLsbD offset := by
  rw [BitVec.getLsbD_eq_extractLsb']
  apply Bool.eq_iff_iff.mpr
  have h := (value.extractLsb' offset 1).isLt
  simp only [Nat.reducePow] at h
  simp only [bne_iff_ne,ne_eq,beq_iff_eq]
  constructor
  · intro hn
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  · intro he
    rw [he]
    decide

theorem dynamicIndexExpr_eval (a index : WordIR.Word) (env : InputEnv) (refs : RefEnv) :
    (dynamicIndexExpr a index).eval env refs =
      if index.signed && (index.expr.eval env refs).toNat >= 2^(index.width-1)
      then 0 else (a.expr.eval env refs).extractLsb' (index.expr.eval env refs).toNat 1 := by
  have hs : (WordIR.Expr.extract 0 (.shift false false a.expr index.expr) : WordIR.Expr 1).eval env refs =
      (a.expr.eval env refs).extractLsb' (index.expr.eval env refs).toNat 1 := by
    apply BitVec.eq_of_toNat_eq
    simp [WordIR.Expr.eval,BitVec.extractLsb'_toNat,Nat.shiftRight_eq_div_pow]
  have hn : (((WordIR.Expr.extract (index.width-1) index.expr : WordIR.Expr 1).eval env refs).toNat != 0) =
      decide ((index.expr.eval env refs).toNat >= 2^(index.width-1)) := by
    rw [extract_expr_eval,extract_one_nonzero,← BitVec.msb_eq_getLsbD_last,BitVec.msb_eq_decide]
  unfold dynamicIndexExpr
  cases hsign : index.signed <;> simp only [hsign,Bool.false_eq_true,if_false,if_true,
    Bool.false_and,Bool.true_and,Bool.false_eq_true,hs]
  change (if _ then _ else _) = _
  rw [hn,hs]
  rfl

theorem WordMeaning.dynamicIndex_eval {width indexWidth : Nat} {sign indexSign : Bool}
    {env : InputEnv} {words : Array WordIR.Word}
    {value : BitVec width} {indexValue : BitVec indexWidth} {a index : WordIR.Word}
    (ha : WordMeaning width sign env words value a)
    (hi : WordMeaning indexWidth indexSign env words indexValue index) :
    (dynamicIndexExpr a index).eval env (wordRefs env words) =
      if indexSign && indexValue.toNat >= 2^(indexWidth-1)
      then 0 else value.extractLsb' indexValue.toNat 1 := by
  rw [dynamicIndexExpr_eval,hi.toNat_eval,hi.sign_eq,hi.width_eq]
  split
  · rfl
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat,ha.toNat_eval]

/-- A statically out-of-range selection has the same explicit zero meaning as
its standard bitvector extraction. -/
theorem extract_out_of_range (value : BitVec width) (offset : Nat) (h : width ≤ offset) :
    value.extractLsb' offset 1 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_zero]
  have hh : value.getLsbD (offset+i) = false := BitVec.getLsbD_ge value _ (by omega)
  simp [hh]

/-- Source keys carry their exact width and signedness context in the actual memo. -/
def MemoSemantic (types : TypeEnv) (env : InputEnv) (ctx : Context) : Prop :=
  ∀ (expr : SourceExpr) (cw : Nat) (cs : Option Bool) (word : WordIR.Word),
    ctx.wordCache[(expr.rtl,cw,cs)]? = some word →
    WordMeaning (expr.width types cw) (expr.sign types cs) env ctx.words
      (expr.eval types env cw cs) word

structure NormInv (sourceTypes : TypeEnv) (env : InputEnv) (ctx : Context) : Prop where
  types : TypeCacheGood sourceTypes ctx.typeCache
  memo : MemoSemantic sourceTypes env ctx

theorem NormInv.empty (types : TypeEnv) (env : InputEnv) (ctx : Context)
    (ht : ctx.typeCache = {}) (hm : ctx.wordCache = {}) : NormInv types env ctx := by
  refine ⟨?_,?_⟩
  · rw [ht]
    exact TypeCacheGood.empty types
  · intro expr cw cs word h
    rw [hm] at h
    simp at h

theorem NormInv.afterInfer {types : TypeEnv} {env : InputEnv} {before after : Context}
    {expr : SourceExpr} {ty : WordIR.Ty} (h : NormInv types env before)
    (result : Inferred types expr before after ty) : NormInv types env after := by
  refine ⟨result.cache,?_⟩
  rw [result.frame]
  exact h.memo

theorem WordMeaning.published {width : Nat} {sign : Bool} {env : InputEnv} {ctx : Context}
    {value : BitVec width} {raw : WordIR.Word}
    (h : WordMeaning width sign env ctx.words value raw) (key : WordKey) :
    WordMeaning width sign env (publishedContext ctx key raw).words value
      (publishedWord ctx raw) := by
  refine ⟨h.width_eq,h.sign_eq,pushed_ref_below _ _,?_⟩
  rw [published_value]
  exact h.value_eq

theorem NormInv.publish {types : TypeEnv} {env : InputEnv} {ctx : Context}
    (h : NormInv types env ctx) (expr : SourceExpr) (cw : Nat) (cs : Option Bool)
    (raw : WordIR.Word)
    (hm : WordMeaning (expr.width types cw) (expr.sign types cs) env ctx.words
      (expr.eval types env cw cs) raw) :
    NormInv types env (publishedContext ctx (expr.rtl,cw,cs) raw) := by
  refine ⟨h.types,?_⟩
  intro query queryWidth querySign word hlookup
  change (ctx.wordCache.insert (expr.rtl,cw,cs) (publishedWord ctx raw))[(query.rtl,queryWidth,querySign)]? = some word at hlookup
  by_cases he : (expr.rtl,cw,cs) = (query.rtl,queryWidth,querySign)
  · have hexpr : expr = query := SourceExpr.rtl_injective (congrArg Prod.fst he)
    have hwidth : cw = queryWidth := congrArg (fun key : WordKey => key.2.1) he
    have hsign : cs = querySign := congrArg (fun key : WordKey => key.2.2) he
    subst query queryWidth querySign
    simp only [Std.HashMap.getElem?_insert_self] at hlookup
    cases hlookup
    exact hm.published _
  · have old : ctx.wordCache[(query.rtl,queryWidth,querySign)]? = some word := by
      simpa only [Std.HashMap.getElem?_insert, beq_iff_eq, he, if_false] using hlookup
    exact (h.memo query queryWidth querySign word old).of_prefix (WordPrefix.push _ _)

structure NormalizedSource (types : TypeEnv) (env : InputEnv) (before after : Context)
    (expr : SourceExpr) (cw : Nat) (cs : Option Bool) (word : WordIR.Word) : Prop where
  inv : NormInv types env after
  frame : NormFrame before after
  topological : Topological after.words
  meaning : WordMeaning (expr.width types cw) (expr.sign types cs) env after.words
    (expr.eval types env cw cs) word

theorem NormalizedSource.publish {types : TypeEnv} {env : InputEnv} {before after : Context}
    {expr : SourceExpr} {cw : Nat} {cs : Option Bool} {raw : WordIR.Word}
    (h : NormalizedSource types env before after expr cw cs raw) :
    NormalizedSource types env before (publishedContext after (expr.rtl,cw,cs) raw)
      expr cw cs (publishedWord after raw) := by
  refine ⟨h.inv.publish expr cw cs raw h.meaning,
    h.frame.trans (NormFrame.published _ _ _),
    h.topological.push raw h.meaning.scope,h.meaning.published _⟩

/-- The actual concatenation fold preserves the semantic memo and word-table
prefix while independently appending each self-determined source value. -/
theorem normalizeConcatTailWith_source (types : TypeEnv) (env : InputEnv)
    (recur : RTL.Expr → Nat → Option Bool → S WordIR.Word)
    (correct : ∀ (expr : SourceExpr) (cw : Nat) (cs : Option Bool)
      {before after : Context} {word : WordIR.Word},
      DeclarationsAgree types before.declarations → NormInv types env before →
      Topological before.words → recur expr.rtl cw cs before = .ok (word,after) →
      NormalizedSource types env before after expr cw cs word)
    (xs : List SourceExpr) (acc : PackedValue) (initial : WordIR.Word)
    {before after : Context} {word : WordIR.Word}
    (hd : DeclarationsAgree types before.declarations)
    (inv : NormInv types env before) (ht : Topological before.words)
    (initialMeaning : PackedMeaning env before.words acc initial)
    (run : normalizeConcatTailWith recur (xs.map SourceExpr.rtl) initial before = .ok (word,after)) :
    NormInv types env after ∧ NormFrame before after ∧ Topological after.words ∧
      PackedMeaning env after.words
        (concatValuesFrom (xs.map (fun x => (⟨x.width types 0,x.eval types env 0 none⟩ : PackedValue))) acc) word := by
  induction xs generalizing acc initial before after word with
  | nil =>
    change Except.ok (initial,before) = .ok (word,after) at run
    cases run
    exact ⟨inv,NormFrame.refl _,ht,initialMeaning⟩
  | cons x xs ih =>
    change (do
      let next ← recur x.rtl 0 none
      normalizeConcatTailWith recur (xs.map SourceExpr.rtl) (concatWord initial next))
      before = .ok (word,after) at run
    obtain ⟨next,mid,hnext,rest⟩ := bind_success (recur x.rtl 0 none) _ run
    have pn := correct x 0 none hd inv ht hnext
    have mn : PackedMeaning env mid.words
        (⟨x.width types 0,x.eval types env 0 none⟩ : PackedValue) next :=
      ⟨pn.meaning.width_eq,rfl,pn.meaning.scope,pn.meaning.value_eq⟩
    have pr := ih (concatValue acc ⟨x.width types 0,x.eval types env 0 none⟩)
      (concatWord initial next) (by rw [pn.frame.source.declarations]; exact hd)
      pn.inv pn.topological (concatWord_meaning (initialMeaning.of_prefix pn.frame.words) mn) rest
    exact ⟨pr.1,pn.frame.trans pr.2.1,pr.2.2.1,pr.2.2.2⟩

/-- Independent scalar selection used to state both the constant and dynamic
branches of actual bit-select normalization. -/
def selectedValue (types : TypeEnv) (env : InputEnv) (index : SourceExpr)
    (value : BitVec width) : BitVec 1 :=
  if (index.ty types).signed && (index.eval types env 0 none).toNat >= 2^((index.ty types).width-1)
  then 0 else value.extractLsb' (index.eval types env 0 none).toNat 1

/-- This is the actual production bit-selection body. -/
abbrev indexBodyWith := normalizeIndexWith

/-- Only literal/identifier fast paths call the legacy constant evaluator inside
the proved fragment. Complex source indices are normalized and folded by the
verified WordIR evaluator instead. -/
theorem atomicIndex_const_sound (types : TypeEnv) (env : InputEnv) (index : SourceExpr)
    (atomic : indexIsAtomic index.rtl = true) {n : Nat}
    (run : constNat index.rtl = .ok n) :
    n = (index.eval types env 0 none).toNat := by
  cases index <;> simp only [SourceExpr.rtl,indexIsAtomic] at atomic
  all_goals try contradiction
  case literal width value =>
    have hr : fromExcept (constNat (SourceConst.mk value (some width)).rtl)
        (default : Context) = .ok (n,default) := by
      change fromExcept (constNat (.lit value (some width))) _ = _
      rw [show constNat (.lit value (some width)) = .ok n from run]
      rfl
    exact (sourceConst_success ⟨value,some width⟩ hr).1.trans
      (SourceConst.toExpr_eval_toNat ⟨value,some width⟩ types env).symm
  case unsized value =>
    have hr : fromExcept (constNat (SourceConst.mk value none).rtl)
        (default : Context) = .ok (n,default) := by
      change fromExcept (constNat (.lit value none)) _ = _
      rw [show constNat (.lit value none) = .ok n from run]
      rfl
    exact (sourceConst_success ⟨value,none⟩ hr).1.trans
      (SourceConst.toExpr_eval_toNat ⟨value,none⟩ types env).symm

/-- Static selection after a sound constant result preserves the source bit,
including explicit undefined-zero behavior. -/
theorem indexStatic_correct (types : TypeEnv) (env : InputEnv)
    (index : SourceExpr) (target n indexWidth : Nat) (indexSigned : Bool)
    (hn : n = (index.eval types env 0 none).toNat)
    (hw : indexWidth = (index.ty types).width)
    (hs : indexSigned = (index.ty types).signed)
    {width : Nat} {sign : Bool} {value : BitVec width} {x : WordIR.Word}
    {before after : Context} {word : WordIR.Word}
    (inv : NormInv types env before) (ht : Topological before.words)
    (base : WordMeaning width sign env before.words value x)
    (run : indexStaticWith x n indexWidth indexSigned target before = .ok (word,after)) :
    NormInv types env after ∧ NormFrame before after ∧ Topological after.words ∧
      WordMeaning target false env after.words
        ((selectedValue types env index value).setWidth target) word := by
  rw [hn,hw,hs] at run
  unfold indexStaticWith at run
  split at run
  · rename_i hguard
    simp only [state_bind_run,state_get_run] at run
    split at run
    · change Except.ok ((⟨target,false,.const 0⟩ : WordIR.Word),before) = .ok (word,after) at run
      cases run
      have selected_zero : selectedValue types env index value = 0 := by
        unfold selectedValue
        split
        · rfl
        · rename_i hnegative
          have hout : width ≤ (index.eval types env 0 none).toNat := by
            simpa [base.width_eq,hnegative] using hguard
          exact extract_out_of_range value _ hout
      refine ⟨inv,NormFrame.refl _,ht,⟨rfl,rfl,True.intro,?_⟩⟩
      rw [selected_zero]
      simp [WordIR.Expr.eval]
    · simp [state_bind_run,state_map_run,state_throw_run] at run
  · rename_i hguard
    change Except.ok ((⟨target,false,.resize false
      (.extract (index.eval types env 0 none).toNat x.expr : WordIR.Expr 1)⟩ : WordIR.Word),before) =
        .ok (word,after) at run
    cases run
    have selected_extract : selectedValue types env index value =
        value.extractLsb' (index.eval types env 0 none).toNat 1 := by
      unfold selectedValue
      split
      · rename_i hnegative
        simp [hnegative] at hguard
      · rfl
    refine ⟨inv,NormFrame.refl _,ht,⟨rfl,rfl,base.scope,?_⟩⟩
    simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rw [eval_resize,base.extract_eval,selected_extract]
    rfl

/-- Both the retained full-domain path and the new value-range path exclude
every unsigned out-of-range offset and every signed negative offset. -/
theorem indexDynamicSafe_sound (words : Array WordIR.Word) (baseWidth : Nat)
    (index : WordIR.Word) (env : InputEnv)
    (accepted : indexDynamicSafe words baseWidth index = true) :
    (index.expr.eval env (wordRefs env words)).toNat < baseWidth ∧
      (index.signed = true →
        (index.expr.eval env (wordRefs env words)).toNat < 2^(index.width-1)) := by
  unfold indexDynamicSafe at accepted
  split at accepted
  · rename_i fullDomain
    simp only [Bool.and_eq_true, Bool.not_eq_true, decide_eq_true_eq] at fullDomain
    refine ⟨lt_of_lt_of_le (index.expr.eval env (wordRefs env words)).isLt fullDomain.2, ?_⟩
    intro signed
    simp [signed] at fullDomain
  · exact WordRange.indexSafe_sound words baseWidth index env accepted

/-- An actual successful strict selector call establishes safety for every
input environment. This is separate from the total zero-refinement value
theorem: an unsafe selector would still have a total two-state denotation. -/
theorem indexDynamic_strict_bounds (x index : WordIR.Word) (target : Nat)
    (env : InputEnv) {before after : Context} {word : WordIR.Word}
    (strict : before.options.undefZero = false)
    (run : indexDynamicWith x index target before = .ok (word,after)) :
    (index.expr.eval env (wordRefs env before.words)).toNat < x.width ∧
      (index.signed = true →
        (index.expr.eval env (wordRefs env before.words)).toNat < 2^(index.width-1)) := by
  cases safe : indexDynamicSafe before.words x.width index with
  | false =>
    simp [indexDynamicWith,state_bind_run,state_get_run,state_map_run,state_throw_run,
      strict,safe] at run
  | true => exact indexDynamicSafe_sound before.words x.width index env safe

/-- The actual strict selector's range guarantee transfers to the independent
source index using its normalization meaning, without a sampled input premise. -/
theorem indexDynamic_source_bounds (types : TypeEnv) (env : InputEnv)
    (index : SourceExpr) (target : Nat)
    {width : Nat} {x wi : WordIR.Word} {before after : Context} {word : WordIR.Word}
    (baseWidth : x.width = width)
    (indexMeaning : WordMeaning (index.width types 0) (index.sign types none)
      env before.words (index.eval types env 0 none) wi)
    (strict : before.options.undefZero = false)
    (run : indexDynamicWith x wi target before = .ok (word,after)) :
    (index.eval types env 0 none).toNat < width ∧
      ((index.ty types).signed = true →
        (index.eval types env 0 none).toNat < 2^((index.ty types).width-1)) := by
  have bound := indexDynamic_strict_bounds x wi target env strict run
  have value := indexMeaning.toNat_eval
  have hw : wi.width = (index.ty types).width := by
    simpa only [SourceExpr.width,Nat.max_zero] using indexMeaning.width_eq
  have hs : wi.signed = (index.ty types).signed := by
    simpa only [SourceExpr.sign,Option.getD_none,Bool.and_true] using indexMeaning.sign_eq
  simpa only [value,baseWidth,hw,hs] using bound

/-- The dynamic production selector is correct from the meanings of both
normalized operands, without a constant-evaluation assumption. -/
theorem indexDynamic_correct (types : TypeEnv) (env : InputEnv)
    (index : SourceExpr) (target : Nat)
    {width : Nat} {sign : Bool} {value : BitVec width} {x wi : WordIR.Word}
    {before after : Context} {word : WordIR.Word}
    (inv : NormInv types env before) (ht : Topological before.words)
    (base : WordMeaning width sign env before.words value x)
    (indexMeaning : WordMeaning (index.width types 0) (index.sign types none)
      env before.words (index.eval types env 0 none) wi)
    (run : indexDynamicWith x wi target before = .ok (word,after)) :
    NormInv types env after ∧ NormFrame before after ∧ Topological after.words ∧
      WordMeaning target false env after.words
        ((selectedValue types env index value).setWidth target) word := by
  have exactRun : Except.ok (ε := String)
      ((⟨target,false,.resize false (dynamicIndexExpr x wi)⟩ : WordIR.Word),before) =
        .ok (word,after) := by
    cases refined : before.options.undefZero <;>
      cases safe : indexDynamicSafe before.words x.width wi <;>
        simp only [indexDynamicWith,state_bind_run,state_get_run,refined,safe,
          Bool.false_eq_true,if_true,if_false,
          Bool.not_false,Bool.not_true,state_pure_run,state_throw_run] at run
    all_goals first | exact run | contradiction
  cases exactRun
  refine ⟨inv,NormFrame.refl _,ht,
    ⟨rfl,rfl,dynamicIndexExpr_scope _ _ base.scope indexMeaning.scope,?_⟩⟩
  simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq]
  rw [eval_resize,base.dynamicIndex_eval indexMeaning]
  simp only [SourceSizing.resize_false,selectedValue,SourceExpr.width,SourceExpr.sign,
    Nat.max_zero,Option.getD_none,Bool.and_true]

/-- Range analysis changes only its own certified metadata. -/
theorem refreshRanges_metadata (context : Context) :
    NormFrame context (refreshRanges context) ∧
    (refreshRanges context).typeCache = context.typeCache ∧
    (refreshRanges context).wordCache = context.wordCache ∧
    (refreshRanges context).words = context.words := by
  cases context with
  | mk design options builder declarations equations values visiting typeCache wordCache words
      lowered wordNodes undefBits sourceRanges rangeCache =>
    cases sourceRanges <;>
      exact ⟨⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,WordPrefix.refl _⟩,rfl,rfl,rfl⟩

theorem refreshRanges_normInv {types : TypeEnv} {env : InputEnv} {context : Context}
    (inv : NormInv types env context) : NormInv types env (refreshRanges context) := by
  have metadata := refreshRanges_metadata context
  refine ⟨?_,?_⟩
  · rw [metadata.2.1]
    exact inv.types
  · intro expr cw cs word hit
    rw [metadata.2.2.1] at hit
    rw [metadata.2.2.2]
    exact inv.memo expr cw cs word hit

/-- A successful scoped selection preserves the selected expression and only
updates range metadata on its nontrivial strict path. -/
theorem indexDynamicScoped_outcome (x index : WordIR.Word) (target : Nat)
    {before after : Context} {word : WordIR.Word}
    (run : indexDynamicScopedWith x index target before = .ok (word,after)) :
    word = (⟨target,false,.resize false (dynamicIndexExpr x index)⟩ : WordIR.Word) ∧
      (after = before ∨ after = refreshRanges before) := by
  cases fast : (before.options.undefZero || (!index.signed && 2^index.width ≤ x.width)) with
  | true =>
    simp only [indexDynamicScopedWith,fast,if_true] at run
    cases run
    exact ⟨rfl,Or.inl rfl⟩
  | false =>
    cases safe : (refreshRanges before).rangeCache.indexSafe x.width index with
    | true =>
      simp only [indexDynamicScopedWith,fast,Bool.false_eq_true,if_false,safe,if_true] at run
      cases run
      exact ⟨rfl,Or.inr rfl⟩
    | false =>
      simp only [indexDynamicScopedWith,fast,Bool.false_eq_true,if_false,safe] at run
      cases run

/-- The actual range-aware production selector retains the independent total
source value. Its stricter acceptance guarantee is proved separately from the
source-equation range contract. -/
theorem indexDynamicScoped_correct (types : TypeEnv) (env : InputEnv)
    (index : SourceExpr) (target : Nat)
    {width : Nat} {sign : Bool} {value : BitVec width} {x wi : WordIR.Word}
    {before after : Context} {word : WordIR.Word}
    (inv : NormInv types env before) (ht : Topological before.words)
    (base : WordMeaning width sign env before.words value x)
    (indexMeaning : WordMeaning (index.width types 0) (index.sign types none)
      env before.words (index.eval types env 0 none) wi)
    (run : indexDynamicScopedWith x wi target before = .ok (word,after)) :
    NormInv types env after ∧ NormFrame before after ∧ Topological after.words ∧
      WordMeaning target false env after.words
        ((selectedValue types env index value).setWidth target) word := by
  obtain ⟨rfl,whereAfter⟩ := indexDynamicScoped_outcome x wi target run
  have meaning : WordMeaning target false env before.words
      ((selectedValue types env index value).setWidth target)
      (⟨target,false,.resize false (dynamicIndexExpr x wi)⟩ : WordIR.Word) := by
    refine ⟨rfl,rfl,dynamicIndexExpr_scope _ _ base.scope indexMeaning.scope,?_⟩
    simp only [BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rw [eval_resize,base.dynamicIndex_eval indexMeaning]
    simp only [SourceSizing.resize_false,selectedValue,SourceExpr.width,SourceExpr.sign,
      Nat.max_zero,Option.getD_none,Bool.and_true]
  rcases whereAfter with rfl | rfl
  · exact ⟨inv,NormFrame.refl _,ht,meaning⟩
  · have metadata := refreshRanges_metadata before
    exact ⟨refreshRanges_normInv inv,metadata.1,
      metadata.2.2.2.symm ▸ ht,metadata.2.2.2.symm ▸ meaning⟩

/-- Actual bit selection is correct for every source index expression. Atomic
indices retain the legacy fast paths; complex indices use the verified WordIR
constant fold or the verified dynamic bounds path. -/
theorem indexBody_correct (types : TypeEnv) (env : InputEnv)
    (recur : RTL.Expr → Nat → Option Bool → S WordIR.Word)
    (correct : ∀ (expr : SourceExpr) (cw : Nat) (cs : Option Bool)
      {before after : Context} {word : WordIR.Word},
      DeclarationsAgree types before.declarations → NormInv types env before →
      Topological before.words → recur expr.rtl cw cs before = .ok (word,after) →
      NormalizedSource types env before after expr cw cs word)
    (index : SourceExpr) (target : Nat)
    {width : Nat} {sign : Bool} {value : BitVec width} {x : WordIR.Word}
    {before after : Context} {word : WordIR.Word}
    (hd : DeclarationsAgree types before.declarations)
    (inv : NormInv types env before) (ht : Topological before.words)
    (base : WordMeaning width sign env before.words value x)
    (run : indexBodyWith recur x index.rtl target before = .ok (word,after)) :
    NormInv types env after ∧ NormFrame before after ∧ Topological after.words ∧
      WordMeaning target false env after.words
        ((selectedValue types env index value).setWidth target) word := by
  obtain ⟨it,typed,hi,rest⟩ := bind_success (infer index.rtl) _ run
  have pt := inferWith_source types defaultNormalizeFuel index hd inv.types hi
  have invTyped := inv.afterInfer pt
  have topTyped : Topological typed.words := by rw [pt.frame]; exact ht
  have declTyped : DeclarationsAgree types typed.declarations := by rw [pt.frame.declarations]; exact hd
  have mt : WordMeaning width sign env typed.words value x := by rw [pt.frame]; exact base
  by_cases atomic : indexIsAtomic index.rtl = true
  · simp only [atomic,if_true] at rest
    cases hc : constNat index.rtl with
    | ok n =>
      simp only [hc] at rest
      have hn := atomicIndex_const_sound types env index atomic hc
      have pr := indexStatic_correct types env index target n it.width it.signed
        hn (congrArg WordIR.Ty.width pt.type_eq) (congrArg WordIR.Ty.signed pt.type_eq)
        invTyped topTyped mt rest
      exact ⟨pr.1,pt.frame.toNorm.trans pr.2.1,pr.2.2.1,pr.2.2.2⟩
    | error error =>
      simp only [hc] at rest
      obtain ⟨wi,ci,hidx,restI⟩ := bind_success (recur index.rtl 0 none) _ rest
      have pi := correct index 0 none declTyped invTyped topTyped hidx
      have pr := indexDynamicScoped_correct types env index target pi.inv pi.topological
        (mt.of_prefix pi.frame.words) pi.meaning restI
      exact ⟨pr.1,pt.frame.toNorm.trans (pi.frame.trans pr.2.1),pr.2.2.1,pr.2.2.2⟩
  · simp only [atomic,if_false,SourceExpr.ofRTL_rtl] at rest
    obtain ⟨wi,ci,hidx,restI⟩ := bind_success (recur index.rtl 0 none) _ rest
    have pi := correct index 0 none declTyped invTyped topTyped hidx
    have ma := mt.of_prefix pi.frame.words
    simp only [state_bind_run,state_get_run] at restI
    cases folded : WordConstEval.constantValue ci.words wi.expr with
    | none =>
      simp only [folded] at restI
      have pr := indexDynamicScoped_correct types env index target pi.inv pi.topological ma pi.meaning restI
      exact ⟨pr.1,pt.frame.toNorm.trans (pi.frame.trans pr.2.1),pr.2.2.1,pr.2.2.2⟩
    | some constant =>
      simp only [folded] at restI
      have hv := WordConstEval.constantValue_sound ci.words wi.expr env folded
      have hn : constant.toNat = (index.eval types env 0 none).toNat := by
        rw [← hv]
        exact pi.meaning.toNat_eval
      have hw : wi.width = (index.ty types).width := by
        simpa only [SourceExpr.width,Nat.max_zero] using pi.meaning.width_eq
      have hs : wi.signed = (index.ty types).signed := by
        simpa only [SourceExpr.sign,Option.getD_none,Bool.and_true] using pi.meaning.sign_eq
      have pr := indexStatic_correct types env index target constant.toNat wi.width wi.signed
        hn hw hs pi.inv pi.topological ma restI
      exact ⟨pr.1,pt.frame.toNorm.trans (pi.frame.trans pr.2.1),pr.2.2.1,pr.2.2.2⟩

/-- Actual normalization preserves the independent contextual source value,
including all memo hits, recursive calls and Word-table publication steps. -/
theorem normalizeWith_source (types : TypeEnv) (fuel : Nat) (env : InputEnv)
    (expr : SourceExpr) (cw : Nat) (cs : Option Bool)
    {before after : Context} {word : WordIR.Word}
    (hd : DeclarationsAgree types before.declarations)
    (inv : NormInv types env before) (ht : Topological before.words)
    (run : normalizeWith fuel expr.rtl cw cs before = .ok (word,after)) :
    NormalizedSource types env before after expr cw cs word := by
  induction fuel generalizing expr cw cs before after word with
  | zero => simp only [normalizeWith_zero] at run; contradiction
  | succ fuel ih =>
    cases hm : before.wordCache[(expr.rtl,cw,cs)]? with
    | some cached =>
      rw [normalizeWith_hit fuel _ _ _ hm] at run
      cases run
      exact ⟨inv,NormFrame.refl _,ht,inv.memo expr cw cs _ hm⟩
    | none =>
      rw [normalizeWith_run,hm] at run
      cases hr : normalizeRawWith (fun e w s => normalizeWith fuel e w s)
          expr.rtl cw cs before with
      | error error => simp [hr] at run
      | ok pair =>
        rcases pair with ⟨raw,mid⟩
        rw [hr] at run
        dsimp only at run
        rw [internWord_run] at run
        cases run
        have result : NormalizedSource types env before mid expr cw cs raw := by
          rw [normalizeRawWith] at hr
          obtain ⟨ty,typed,hi,rest⟩ := bind_success (infer expr.rtl) _ hr
          have pt := inferWith_source types defaultNormalizeFuel expr hd inv.types hi
          rw [pt.type_eq] at rest
          obtain ⟨checkedWidth,checked,hb,branch⟩ :=
            bind_success (bounded (max (expr.ty types).width cw)) _ rest
          have bounds := bounded_success (max (expr.ty types).width cw) hb
          have hw : checkedWidth = expr.width types cw := bounds.1
          have hchecked : checked = typed := bounds.2
          subst checked
          rw [hw] at branch
          have invTyped := inv.afterInfer pt
          have topTyped : Topological typed.words := by rw [pt.frame]; exact ht
          have declTyped : DeclarationsAgree types typed.declarations := by
            rw [pt.frame.declarations]
            exact hd
          cases expr with
          | ident name =>
            change Except.ok ((⟨max (types name).width cw,(types name).signed && cs.getD true,
              .resize ((types name).signed && cs.getD true) (.input (types name).width name)⟩ : WordIR.Word),typed) =
              .ok (raw,mid) at branch
            cases branch
            refine ⟨invTyped,pt.frame.toNorm,topTyped,⟨rfl,rfl,True.intro,?_⟩⟩
            simp only [SourceExpr.width,SourceExpr.ty,BitVec.ofNat_toNat,BitVec.setWidth_eq]
            exact eval_resize _ _ _ _ _
          | literal width value =>
            change Except.ok ((⟨max width cw,false,
              .resize false (.const (BitVec.ofNat width value))⟩ : WordIR.Word),typed) =
              .ok (raw,mid) at branch
            cases branch
            refine ⟨invTyped,pt.frame.toNorm,topTyped,⟨rfl,rfl,True.intro,?_⟩⟩
            simp only [SourceExpr.width,SourceExpr.ty,BitVec.ofNat_toNat,BitVec.setWidth_eq]
            exact eval_resize _ _ _ _ _
          | unsized value =>
            let w := (.unsized value : SourceExpr).width types cw
            let sign := (.unsized value : SourceExpr).sign types cs
            change Except.ok ((⟨w,sign,
              .resize sign (.const (BitVec.ofNat (unsizedWidth value) value))⟩ : WordIR.Word),typed) =
              .ok (raw,mid) at branch
            cases branch
            refine ⟨invTyped,pt.frame.toNorm,topTyped,⟨rfl,rfl,True.intro,?_⟩⟩
            simp only [w,SourceExpr.width,SourceExpr.ty,BitVec.ofNat_toNat,BitVec.setWidth_eq]
            exact eval_resize _ _ _ _ _
          | binary op a b =>
            let w := (.binary op a b : SourceExpr).width types cw
            let sign := (.binary op a b : SourceExpr).sign types cs
            have branch' : (do
              let a ← normalizeWith fuel a.rtl w (some sign)
              let b ← normalizeWith fuel b.rtl w (some sign)
              pure (⟨w,sign,.binary op (.resize sign a.expr) (.resize sign b.expr)⟩ : WordIR.Word))
                typed = .ok (raw,mid) := by cases op <;> exact branch
            obtain ⟨wa,ca,ha,restA⟩ := bind_success
              (normalizeWith fuel a.rtl w (some sign)) _ branch'
            have pa := ih a w (some sign) declTyped invTyped topTyped ha
            obtain ⟨wb,cb,hb,restB⟩ := bind_success
              (normalizeWith fuel b.rtl w (some sign)) _ restA
            have pb := ih b w (some sign)
              (by rw [pa.frame.source.declarations]; exact declTyped)
              pa.inv pa.topological hb
            change Except.ok ((⟨w,sign,.binary op (.resize sign wa.expr) (.resize sign wb.expr)⟩ : WordIR.Word),cb) =
              .ok (raw,mid) at restB
            cases restB
            have ma := pa.meaning.of_prefix pb.frame.words
            refine ⟨pb.inv,pt.frame.toNorm.trans (pa.frame.trans pb.frame),pb.topological,
              ⟨rfl,rfl,⟨ma.scope,pb.meaning.scope⟩,?_⟩⟩
            simp only [w,SourceExpr.width,SourceExpr.ty,BitVec.ofNat_toNat,BitVec.setWidth_eq]
            rw [binary_expr_eval,ma.resize_eval,pb.meaning.resize_eval]
            rfl
          | xnor alternate a b =>
            let w := (.xnor alternate a b : SourceExpr).width types cw
            let sign := (.xnor alternate a b : SourceExpr).sign types cs
            have branch' : (do
              let a ← normalizeWith fuel a.rtl w (some sign)
              let b ← normalizeWith fuel b.rtl w (some sign)
              pure (⟨w,sign,.unary .bnot (.binary .bxor
                (.resize sign a.expr) (.resize sign b.expr))⟩ : WordIR.Word))
                typed = .ok (raw,mid) := by cases alternate <;> exact branch
            obtain ⟨wa,ca,ha,restA⟩ := bind_success
              (normalizeWith fuel a.rtl w (some sign)) _ branch'
            have pa := ih a w (some sign) declTyped invTyped topTyped ha
            obtain ⟨wb,cb,hb,restB⟩ := bind_success
              (normalizeWith fuel b.rtl w (some sign)) _ restA
            have pb := ih b w (some sign)
              (by rw [pa.frame.source.declarations]; exact declTyped)
              pa.inv pa.topological hb
            change Except.ok ((⟨w,sign,.unary .bnot (.binary .bxor
              (.resize sign wa.expr) (.resize sign wb.expr))⟩ : WordIR.Word),cb) =
              .ok (raw,mid) at restB
            cases restB
            have ma := pa.meaning.of_prefix pb.frame.words
            refine ⟨pb.inv,pt.frame.toNorm.trans (pa.frame.trans pb.frame),pb.topological,
              ⟨rfl,rfl,⟨ma.scope,pb.meaning.scope⟩,?_⟩⟩
            simp only [w,SourceExpr.width,SourceExpr.ty,BitVec.ofNat_toNat,BitVec.setWidth_eq]
            change ~~~(((WordIR.Expr.resize sign wa.expr : WordIR.Expr w).eval env (wordRefs env mid.words)) ^^^
                ((WordIR.Expr.resize sign wb.expr : WordIR.Expr w).eval env (wordRefs env mid.words))) = _
            rw [ma.resize_eval,pb.meaning.resize_eval]
            rfl
          | unary op inner =>
            by_cases hn : op = .lnot
            · subst op
              let w := max 1 cw
              change (do
                let x ← normalizeWith fuel inner.rtl 0 none
                pure (⟨w,false,.resize false (.unary .bnot (.reduce .any x.expr))⟩ : WordIR.Word))
                  typed = .ok (raw,mid) at branch
              obtain ⟨wi,ci,hi,restI⟩ := bind_success (normalizeWith fuel inner.rtl 0 none) _ branch
              have pi := ih inner 0 none declTyped invTyped topTyped hi
              change Except.ok ((⟨w,false,.resize false (.unary .bnot (.reduce .any wi.expr))⟩ : WordIR.Word),ci) =
                .ok (raw,mid) at restI
              cases restI
              refine ⟨pi.inv,pt.frame.toNorm.trans pi.frame,pi.topological,
                ⟨rfl,rfl,pi.meaning.scope,?_⟩⟩
              simp only [w,SourceExpr.width,SourceExpr.ty,BitVec.ofNat_toNat,BitVec.setWidth_eq]
              rw [eval_resize]
              change resize w false (~~~((WordIR.Expr.reduce .any wi.expr).eval env (wordRefs env mid.words))) = _
              rw [pi.meaning.truth_eval,boolBit_not]
              simp only [bne, Bool.not_not]
              rfl
            · let w := (.unary op inner : SourceExpr).width types cw
              let sign := (.unary op inner : SourceExpr).sign types cs
              have branch' : (do
                let x ← normalizeWith fuel inner.rtl w (some sign)
                pure (⟨w,sign,arithmeticUnaryExpr op (.resize sign x.expr)⟩ : WordIR.Word))
                  typed = .ok (raw,mid) := by
                cases op <;> first | exact branch | exact False.elim (hn rfl)
              obtain ⟨wi,ci,hi,restI⟩ := bind_success (normalizeWith fuel inner.rtl w (some sign)) _ branch'
              have pi := ih inner w (some sign) declTyped invTyped topTyped hi
              change Except.ok ((⟨w,sign,arithmeticUnaryExpr op (.resize sign wi.expr)⟩ : WordIR.Word),ci) =
                .ok (raw,mid) at restI
              cases restI
              refine ⟨pi.inv,pt.frame.toNorm.trans pi.frame,pi.topological,
                ⟨rfl,rfl,arithmeticUnaryExpr_scope _ _ pi.meaning.scope,?_⟩⟩
              simp only [w,SourceExpr.width,BitVec.ofNat_toNat,BitVec.setWidth_eq]
              rw [arithmeticUnaryExpr_eval _ hn,pi.meaning.resize_eval]
              cases op <;> first | rfl | exact False.elim (hn rfl)
          | compare op a b =>
            let w := max 1 cw
            have branch' : (do
              let ta ← infer a.rtl
              let tb ← infer b.rtl
              let n := max ta.width tb.width
              let sign := ta.signed && tb.signed
              let x ← normalizeWith fuel a.rtl n (some sign)
              let y ← normalizeWith fuel b.rtl n (some sign)
              pure (⟨w,false,.resize false (comparisonExpr op sign
                (.resize sign x.expr : WordIR.Expr n) (.resize sign y.expr))⟩ : WordIR.Word))
                  typed = .ok (raw,mid) := by cases op <;> exact branch
            obtain ⟨ta,ca,hta,restTA⟩ := bind_success (infer a.rtl) _ branch'
            have pta := inferWith_source types defaultNormalizeFuel a declTyped invTyped.types hta
            obtain ⟨tb,cb,htb,restTB⟩ := bind_success (infer b.rtl) _ restTA
            have ptb := inferWith_source types defaultNormalizeFuel b
              (by rw [pta.frame.declarations]; exact declTyped) pta.cache htb
            rw [pta.type_eq,ptb.type_eq] at restTB
            let n := max (a.ty types).width (b.ty types).width
            let sign := (a.ty types).signed && (b.ty types).signed
            change (do
              let x ← normalizeWith fuel a.rtl n (some sign)
              let y ← normalizeWith fuel b.rtl n (some sign)
              pure (⟨w,false,.resize false (comparisonExpr op sign
                (.resize sign x.expr : WordIR.Expr n) (.resize sign y.expr))⟩ : WordIR.Word)) cb = .ok (raw,mid) at restTB
            obtain ⟨wa,na,ha,restA⟩ := bind_success
              (normalizeWith fuel a.rtl n (some sign)) _ restTB
            have pa := ih a n (some sign)
              (by rw [ptb.frame.declarations,pta.frame.declarations]; exact declTyped)
              ((invTyped.afterInfer pta).afterInfer ptb)
              (by rw [ptb.frame,pta.frame]; exact topTyped) ha
            obtain ⟨wb,nb,hb,restB⟩ := bind_success
              (normalizeWith fuel b.rtl n (some sign)) _ restA
            have pb := ih b n (some sign)
              (by rw [pa.frame.source.declarations,ptb.frame.declarations,pta.frame.declarations]; exact declTyped)
              pa.inv pa.topological hb
            change Except.ok ((⟨w,false,.resize false (comparisonExpr op sign
              (.resize sign wa.expr : WordIR.Expr n) (.resize sign wb.expr))⟩ : WordIR.Word),nb) =
              .ok (raw,mid) at restB
            cases restB
            have ma := pa.meaning.of_prefix pb.frame.words
            refine ⟨pb.inv,pt.frame.toNorm.trans (pta.frame.toNorm.trans
              (ptb.frame.toNorm.trans (pa.frame.trans pb.frame))),pb.topological,
              ⟨rfl,rfl,comparisonExpr_scope _ _ _ _ ma.scope pb.meaning.scope,?_⟩⟩
            simp only [w,SourceExpr.width,SourceExpr.ty,BitVec.ofNat_toNat,BitVec.setWidth_eq]
            rw [eval_resize,comparisonExpr_eval,ma.resize_eval,pb.meaning.resize_eval]
            rfl
          | shift left arithmetic a b =>
            let w := (.shift left arithmetic a b : SourceExpr).width types cw
            let sign := (.shift left arithmetic a b : SourceExpr).sign types cs
            have branch' : (do
              let a ← normalizeWith fuel a.rtl w (some sign)
              let b ← normalizeWith fuel b.rtl 0 none
              pure (⟨w,sign,.shift left ((!left && arithmetic) && sign)
                (.resize sign a.expr) b.expr⟩ : WordIR.Word))
                  typed = .ok (raw,mid) := by cases left <;> cases arithmetic <;> exact branch
            obtain ⟨wa,ca,ha,restA⟩ := bind_success
              (normalizeWith fuel a.rtl w (some sign)) _ branch'
            have pa := ih a w (some sign) declTyped invTyped topTyped ha
            obtain ⟨wb,cb,hb,restB⟩ := bind_success (normalizeWith fuel b.rtl 0 none) _ restA
            have pb := ih b 0 none
              (by rw [pa.frame.source.declarations]; exact declTyped)
              pa.inv pa.topological hb
            change Except.ok ((⟨w,sign,.shift left ((!left && arithmetic) && sign)
              (.resize sign wa.expr) wb.expr⟩ : WordIR.Word),cb) = .ok (raw,mid) at restB
            cases restB
            have ma := pa.meaning.of_prefix pb.frame.words
            refine ⟨pb.inv,pt.frame.toNorm.trans (pa.frame.trans pb.frame),pb.topological,
              ⟨rfl,rfl,⟨ma.scope,pb.meaning.scope⟩,?_⟩⟩
            simp only [w,SourceExpr.width,SourceExpr.ty,BitVec.ofNat_toNat,BitVec.setWidth_eq]
            rw [shift_expr_eval,ma.resize_eval,pb.meaning.toNat_eval]
            rfl
          | mux condition a b =>
            let w := (.mux condition a b : SourceExpr).width types cw
            let sign := (.mux condition a b : SourceExpr).sign types cs
            change (do
              let c ← normalizeWith fuel condition.rtl 0 none
              match WordConstEval.constantValue (← get).words c.expr with
              | some value =>
                if value.toNat != 0 then
                  let a ← normalizeWith fuel a.rtl w (some sign)
                  pure (⟨w,sign,.resize sign a.expr⟩ : WordIR.Word)
                else
                  let b ← normalizeWith fuel b.rtl w (some sign)
                  pure (⟨w,sign,.resize sign b.expr⟩ : WordIR.Word)
              | none =>
                let a ← normalizeWith fuel a.rtl w (some sign)
                let b ← normalizeWith fuel b.rtl w (some sign)
                pure (⟨w,sign,.mux (.reduce .any c.expr)
                  (.resize sign a.expr) (.resize sign b.expr)⟩ : WordIR.Word))
                  typed = .ok (raw,mid) at branch
            obtain ⟨wc,cc,hc,restC⟩ := bind_success
              (normalizeWith fuel condition.rtl 0 none) _ branch
            have pc := ih condition 0 none declTyped invTyped topTyped hc
            have dc : DeclarationsAgree types cc.declarations := by
              rw [pc.frame.source.declarations]; exact declTyped
            simp only [state_bind_run,state_get_run] at restC
            cases folded : WordConstEval.constantValue cc.words wc.expr with
            | some constant =>
              simp only [folded] at restC
              have hcNat : (condition.eval types env 0 none).toNat = constant.toNat := by
                rw [← pc.meaning.toNat_eval,
                  WordConstEval.constantValue_sound cc.words wc.expr env folded]
              split at restC
              · rename_i chosen
                obtain ⟨wa,ca,ha,restA⟩ := bind_success
                  (normalizeWith fuel a.rtl w (some sign)) _ restC
                have pa := ih a w (some sign) dc pc.inv pc.topological ha
                change Except.ok ((⟨w,sign,.resize sign wa.expr⟩ : WordIR.Word),ca) =
                  .ok (raw,mid) at restA
                cases restA
                refine ⟨pa.inv,pt.frame.toNorm.trans (pc.frame.trans pa.frame),pa.topological,
                  ⟨rfl,rfl,pa.meaning.scope,?_⟩⟩
                simp only [w,SourceExpr.width,SourceExpr.ty,BitVec.ofNat_toNat,BitVec.setWidth_eq]
                rw [pa.meaning.resize_eval]
                change SourceSizing.resize w sign (a.eval types env w (some sign)) =
                  (SourceExpr.mux condition a b).eval types env cw cs
                simp only [SourceExpr.eval,hcNat,chosen,Bool.false_eq_true,if_true,if_false,w,sign]
              · rename_i chosen
                obtain ⟨wb,cb,hb,restB⟩ := bind_success
                  (normalizeWith fuel b.rtl w (some sign)) _ restC
                have pb := ih b w (some sign) dc pc.inv pc.topological hb
                change Except.ok ((⟨w,sign,.resize sign wb.expr⟩ : WordIR.Word),cb) =
                  .ok (raw,mid) at restB
                cases restB
                refine ⟨pb.inv,pt.frame.toNorm.trans (pc.frame.trans pb.frame),pb.topological,
                  ⟨rfl,rfl,pb.meaning.scope,?_⟩⟩
                simp only [w,SourceExpr.width,SourceExpr.ty,BitVec.ofNat_toNat,BitVec.setWidth_eq]
                rw [pb.meaning.resize_eval]
                change SourceSizing.resize w sign (b.eval types env w (some sign)) =
                  (SourceExpr.mux condition a b).eval types env cw cs
                simp only [SourceExpr.eval,hcNat,chosen,Bool.false_eq_true,if_true,if_false,w,sign]
            | none =>
              simp only [folded] at restC
              obtain ⟨wa,ca,ha,restA⟩ := bind_success
                (normalizeWith fuel a.rtl w (some sign)) _ restC
              have pa := ih a w (some sign) dc pc.inv pc.topological ha
              obtain ⟨wb,cb,hb,restB⟩ := bind_success
                (normalizeWith fuel b.rtl w (some sign)) _ restA
              have pb := ih b w (some sign)
                (by rw [pa.frame.source.declarations]; exact dc)
                pa.inv pa.topological hb
              change Except.ok ((⟨w,sign,.mux (.reduce .any wc.expr)
                (.resize sign wa.expr) (.resize sign wb.expr)⟩ : WordIR.Word),cb) =
                  .ok (raw,mid) at restB
              cases restB
              have mc := pc.meaning.of_prefix (pa.frame.words.trans pb.frame.words)
              have ma := pa.meaning.of_prefix pb.frame.words
              refine ⟨pb.inv,pt.frame.toNorm.trans (pc.frame.trans (pa.frame.trans pb.frame)),pb.topological,
                ⟨rfl,rfl,⟨mc.scope,ma.scope,pb.meaning.scope⟩,?_⟩⟩
              simp only [w,SourceExpr.width,SourceExpr.ty,BitVec.ofNat_toNat,BitVec.setWidth_eq]
              change (if ((WordIR.Expr.reduce .any wc.expr).eval env (wordRefs env mid.words)).toNat != 0 then
                  (WordIR.Expr.resize sign wa.expr : WordIR.Expr w).eval env (wordRefs env mid.words)
                else (WordIR.Expr.resize sign wb.expr : WordIR.Expr w).eval env (wordRefs env mid.words)) = _
              rw [mc.truth_eval,boolBit_nonzero,ma.resize_eval,pb.meaning.resize_eval]
              rfl
          | logical isAnd a b =>
            let w := max 1 cw
            have branch' : (do
              let a ← normalizeWith fuel a.rtl 0 none
              let b ← normalizeWith fuel b.rtl 0 none
              pure (⟨w,false,.resize false (.binary (if isAnd then .band else .bor)
                (.reduce .any a.expr) (.reduce .any b.expr))⟩ : WordIR.Word))
                  typed = .ok (raw,mid) := by cases isAnd <;> exact branch
            obtain ⟨wa,ca,ha,restA⟩ := bind_success (normalizeWith fuel a.rtl 0 none) _ branch'
            have pa := ih a 0 none declTyped invTyped topTyped ha
            obtain ⟨wb,cb,hb,restB⟩ := bind_success (normalizeWith fuel b.rtl 0 none) _ restA
            have pb := ih b 0 none
              (by rw [pa.frame.source.declarations]; exact declTyped)
              pa.inv pa.topological hb
            change Except.ok ((⟨w,false,.resize false (.binary (if isAnd then .band else .bor)
              (.reduce .any wa.expr) (.reduce .any wb.expr))⟩ : WordIR.Word),cb) =
              .ok (raw,mid) at restB
            cases restB
            have ma := pa.meaning.of_prefix pb.frame.words
            refine ⟨pb.inv,pt.frame.toNorm.trans (pa.frame.trans pb.frame),pb.topological,
              ⟨rfl,rfl,⟨ma.scope,pb.meaning.scope⟩,?_⟩⟩
            simp only [w,SourceExpr.width,SourceExpr.ty,BitVec.ofNat_toNat,BitVec.setWidth_eq]
            rw [eval_resize,binary_expr_eval,ma.truth_eval,pb.meaning.truth_eval]
            cases isAnd <;> simp only [Bool.false_eq_true,if_false,if_true,evalBinary,boolBit_and,boolBit_or]
            all_goals rfl
          | reduce op inner =>
            let w := max 1 cw
            have branch' : (do
              let x ← normalizeWith fuel inner.rtl 0 none
              pure (⟨w,false,.resize false (reductionExpr op x.expr)⟩ : WordIR.Word))
                typed = .ok (raw,mid) := by cases op <;> exact branch
            obtain ⟨wi,ci,hi,restI⟩ := bind_success (normalizeWith fuel inner.rtl 0 none) _ branch'
            have pi := ih inner 0 none declTyped invTyped topTyped hi
            change Except.ok ((⟨w,false,.resize false (reductionExpr op wi.expr)⟩ : WordIR.Word),ci) =
              .ok (raw,mid) at restI
            cases restI
            refine ⟨pi.inv,pt.frame.toNorm.trans pi.frame,pi.topological,
              ⟨rfl,rfl,reductionExpr_scope _ _ pi.meaning.scope,?_⟩⟩
            simp only [w,SourceExpr.width,SourceExpr.ty,BitVec.ofNat_toNat,BitVec.setWidth_eq]
            rw [eval_resize,pi.meaning.reduction_eval]
            rfl
          | concat xs =>
            let w := (.concat xs : SourceExpr).width types cw
            simp only [SourceExpr.rtl,SourceExpr.rtlList_eq_map,List.toList_toArray] at branch
            cases xs with
            | nil => simp [state_bind_run,state_map_run,state_throw_run] at branch
            | cons first tail =>
              change (do
                let initial ← normalizeWith fuel first.rtl 0 none
                let result ← normalizeConcatTailWith
                  (fun e w s => normalizeWith fuel e w s) (tail.map SourceExpr.rtl) initial
                pure (⟨w,false,.resize false result.expr⟩ : WordIR.Word))
                  typed = .ok (raw,mid) at branch
              obtain ⟨initial,ci,hi,restI⟩ := bind_success (normalizeWith fuel first.rtl 0 none) _ branch
              have pi := ih first 0 none declTyped invTyped topTyped hi
              obtain ⟨result,cr,hr,restR⟩ := bind_success
                (normalizeConcatTailWith (fun e w s => normalizeWith fuel e w s)
                  (tail.map SourceExpr.rtl) initial) _ restI
              have mi : PackedMeaning env ci.words
                  (⟨first.width types 0,first.eval types env 0 none⟩ : PackedValue) initial :=
                ⟨pi.meaning.width_eq,rfl,pi.meaning.scope,pi.meaning.value_eq⟩
              have pr := normalizeConcatTailWith_source types env
                (fun e w s => normalizeWith fuel e w s) ih tail _ initial
                (by rw [pi.frame.source.declarations]; exact declTyped)
                pi.inv pi.topological mi hr
              change Except.ok ((⟨w,false,.resize false result.expr⟩ : WordIR.Word),cr) = .ok (raw,mid) at restR
              cases restR
              refine ⟨pr.1,pt.frame.toNorm.trans (pi.frame.trans pr.2.1),pr.2.2.1,
                ⟨rfl,rfl,pr.2.2.2.scope,?_⟩⟩
              simp only [w,SourceExpr.width,SourceExpr.ty,BitVec.ofNat_toNat,BitVec.setWidth_eq]
              rw [pr.2.2.2.resize_eval]
              simp only [SourceSizing.resize_false,SourceExpr.eval,SourceExpr.evalList,
                SourceExpr.evalList_eq_map,concatValues]
              rw [SourceExpr.evalList_eq_map]
              rfl
          | replicate count inner =>
            let w := (.replicate count inner : SourceExpr).width types cw
            change (do
              let n ← fromExcept (constNat count.rtl)
              if n == 0 then throw "zero repetition"
              let x ← normalizeWith fuel inner.rtl 0 none
              let result := repeatWordFrom x x (n-1)
              pure (⟨w,false,.resize false result.expr⟩ : WordIR.Word))
                typed = .ok (raw,mid) at branch
            obtain ⟨n,cn,hn,restN⟩ := bind_success (fromExcept (constNat count.rtl)) _ branch
            have pn := sourceConst_success count hn
            rw [pn.1,pn.2] at restN
            split at restN
            · simp [state_bind_run,state_map_run,state_throw_run] at restN
            · rename_i nonzero
              simp only [pure_bind] at restN
              obtain ⟨wi,ci,hi,restI⟩ := bind_success (normalizeWith fuel inner.rtl 0 none) _ restN
              have pi := ih inner 0 none declTyped invTyped topTyped hi
              change Except.ok ((⟨w,false,.resize false (repeatWordFrom wi wi (count.eval-1)).expr⟩ : WordIR.Word),ci) =
                .ok (raw,mid) at restI
              cases restI
              have mi : PackedMeaning env mid.words
                  (⟨inner.width types 0,inner.eval types env 0 none⟩ : PackedValue) wi :=
                ⟨pi.meaning.width_eq,rfl,pi.meaning.scope,pi.meaning.value_eq⟩
              have mr := repeatWordFrom_meaning mi mi (count.eval-1)
              refine ⟨pi.inv,pt.frame.toNorm.trans pi.frame,pi.topological,
                ⟨rfl,rfl,mr.scope,?_⟩⟩
              simp only [w,SourceExpr.width,SourceExpr.ty,BitVec.ofNat_toNat,BitVec.setWidth_eq]
              rw [mr.resize_eval]
              simp only [SourceSizing.resize_false,SourceExpr.eval]
              rw [if_neg nonzero]
              rfl
          | slice inner high low =>
            let w := (.slice inner high low : SourceExpr).width types cw
            change (do
              let x ← normalizeWith fuel inner.rtl 0 none
              let l ← fromExcept (constNat low.rtl)
              pure (⟨w,false,.resize false (.extract l x.expr : WordIR.Expr (high.eval-low.eval+1))⟩ : WordIR.Word))
                typed = .ok (raw,mid) at branch
            obtain ⟨wi,ci,hi,restI⟩ := bind_success (normalizeWith fuel inner.rtl 0 none) _ branch
            have pi := ih inner 0 none declTyped invTyped topTyped hi
            obtain ⟨l,cl,hl,restL⟩ := bind_success (fromExcept (constNat low.rtl)) _ restI
            have pl := sourceConst_success low hl
            rw [pl.1,pl.2] at restL
            change Except.ok ((⟨w,false,.resize false
              (.extract low.eval wi.expr : WordIR.Expr (high.eval-low.eval+1))⟩ : WordIR.Word),ci) = .ok (raw,mid) at restL
            cases restL
            refine ⟨pi.inv,pt.frame.toNorm.trans pi.frame,pi.topological,
              ⟨rfl,rfl,pi.meaning.scope,?_⟩⟩
            simp only [w,SourceExpr.width,SourceExpr.ty,BitVec.ofNat_toNat,BitVec.setWidth_eq]
            rw [eval_resize,pi.meaning.extract_eval]
            rfl
          | indexExpr inner index =>
            let w := max 1 cw
            change (do
              let x ← normalizeWith fuel inner.rtl 0 none
              indexBodyWith (fun e w s => normalizeWith fuel e w s) x index.rtl w)
                typed = .ok (raw,mid) at branch
            obtain ⟨wi,ci,hi,restI⟩ := bind_success (normalizeWith fuel inner.rtl 0 none) _ branch
            have pi := ih inner 0 none declTyped invTyped topTyped hi
            have pr := indexBody_correct types env (fun e w s => normalizeWith fuel e w s)
              ih index w
              (by rw [pi.frame.source.declarations]; exact declTyped)
              pi.inv pi.topological pi.meaning restI
            refine ⟨pr.1,pt.frame.toNorm.trans (pi.frame.trans pr.2.1),pr.2.2.1,?_⟩
            simpa only [SourceExpr.width,SourceExpr.ty,SourceExpr.sign,Bool.false_and,
              SourceExpr.eval,selectedValue] using pr.2.2.2
          | signed requested inner =>
            let w := (.signed requested inner : SourceExpr).width types cw
            let sign := requested && cs.getD true
            change (do
              let x ← normalizeWith fuel inner.rtl 0 none
              pure (⟨w,sign,.resize sign x.expr⟩ : WordIR.Word)) typed = .ok (raw,mid) at branch
            obtain ⟨wi,ci,hi,restI⟩ := bind_success (normalizeWith fuel inner.rtl 0 none) _ branch
            have pi := ih inner 0 none declTyped invTyped topTyped hi
            change Except.ok ((⟨w,sign,.resize sign wi.expr⟩ : WordIR.Word),ci) = .ok (raw,mid) at restI
            cases restI
            refine ⟨pi.inv,pt.frame.toNorm.trans pi.frame,pi.topological,
              ⟨rfl,rfl,pi.meaning.scope,?_⟩⟩
            simp only [w,SourceExpr.width,SourceExpr.ty,BitVec.ofNat_toNat,BitVec.setWidth_eq]
            exact pi.meaning.resize_eval w sign
          | cast width inner =>
            let w := max width cw
            change (do
              let x ← normalizeWith fuel inner.rtl width none
              pure (⟨w,false,.resize false (.resize x.signed x.expr : WordIR.Expr width)⟩ : WordIR.Word))
                typed = .ok (raw,mid) at branch
            obtain ⟨wi,ci,hi,restI⟩ := bind_success (normalizeWith fuel inner.rtl width none) _ branch
            have pi := ih inner width none declTyped invTyped topTyped hi
            change Except.ok ((⟨w,false,.resize false (.resize wi.signed wi.expr : WordIR.Expr width)⟩ : WordIR.Word),ci) =
              .ok (raw,mid) at restI
            cases restI
            refine ⟨pi.inv,pt.frame.toNorm.trans pi.frame,pi.topological,
              ⟨rfl,rfl,pi.meaning.scope,?_⟩⟩
            simp only [w,SourceExpr.width,SourceExpr.ty,BitVec.ofNat_toNat,BitVec.setWidth_eq]
            change (WordIR.Expr.resize false (.resize wi.signed wi.expr : WordIR.Expr width) : WordIR.Expr w).eval
                env (wordRefs env mid.words) = _
            rw [eval_resize,pi.meaning.resize_eval,pi.meaning.sign_eq]
            rfl
          | coerce width storedSign inner =>
            let w := max width cw
            let sign := storedSign && cs.getD true
            change (do
              let n ← bounded width
              let x ← normalizeWith fuel inner.rtl n none
              pure (⟨w,sign,.resize sign (.resize x.signed x.expr : WordIR.Expr n)⟩ : WordIR.Word))
                typed = .ok (raw,mid) at branch
            obtain ⟨n,checked,hb,restB⟩ := bind_success (bounded width) _ branch
            have bounds := bounded_success width hb
            rw [bounds.1,bounds.2] at restB
            obtain ⟨wi,ci,hi,restI⟩ := bind_success (normalizeWith fuel inner.rtl width none) _ restB
            have pi := ih inner width none declTyped invTyped topTyped hi
            change Except.ok ((⟨w,sign,.resize sign (.resize wi.signed wi.expr : WordIR.Expr width)⟩ : WordIR.Word),ci) =
              .ok (raw,mid) at restI
            cases restI
            refine ⟨pi.inv,pt.frame.toNorm.trans pi.frame,pi.topological,
              ⟨rfl,rfl,pi.meaning.scope,?_⟩⟩
            simp only [w,SourceExpr.width,SourceExpr.ty,BitVec.ofNat_toNat,BitVec.setWidth_eq]
            change (WordIR.Expr.resize sign (.resize wi.signed wi.expr : WordIR.Expr width) : WordIR.Expr w).eval
                env (wordRefs env mid.words) = _
            rw [eval_resize,pi.meaning.resize_eval,pi.meaning.sign_eq]
            rfl
          | coerceSized value literalWidth storedSign inner =>
            let width := (SourceConst.mk value (some literalWidth)).eval
            let w := max width cw
            let sign := storedSign && cs.getD true
            change (do
              let n ← castWidth (.lit value (some literalWidth))
              let x ← normalizeWith fuel inner.rtl n none
              pure (⟨w,sign,.resize sign (.resize x.signed x.expr : WordIR.Expr n)⟩ : WordIR.Word))
                typed = .ok (raw,mid) at branch
            obtain ⟨n,checked,hb,restB⟩ := bind_success
              (castWidth (.lit value (some literalWidth))) _ branch
            have bounds := castWidth_sized_success value literalWidth hb
            rw [bounds.1,bounds.2] at restB
            obtain ⟨wi,ci,hi,restI⟩ := bind_success (normalizeWith fuel inner.rtl width none) _ restB
            have pi := ih inner width none declTyped invTyped topTyped hi
            change Except.ok ((⟨w,sign,.resize sign (.resize wi.signed wi.expr : WordIR.Expr width)⟩ : WordIR.Word),ci) =
              .ok (raw,mid) at restI
            cases restI
            refine ⟨pi.inv,pt.frame.toNorm.trans pi.frame,pi.topological,
              ⟨rfl,rfl,pi.meaning.scope,?_⟩⟩
            simp only [w,width,SourceExpr.width,SourceExpr.ty,BitVec.ofNat_toNat,BitVec.setWidth_eq]
            change (WordIR.Expr.resize sign (.resize wi.signed wi.expr : WordIR.Expr width) : WordIR.Expr w).eval
                env (wordRefs env mid.words) = _
            rw [eval_resize,pi.meaning.resize_eval,pi.meaning.sign_eq]
            rfl
        exact result.publish

theorem normInv_resolverClosed (types : TypeEnv) (env : InputEnv) :
    ResolverClosed (NormInv types env) where
  builder _ _ h := ⟨h.types,h.memo⟩
  lowered _ _ h := ⟨h.types,h.memo⟩
  mark _ _ h := ⟨h.types,h.memo⟩
  publish _ _ _ h := ⟨h.types,h.memo⟩

end LeanEDA.ContextualNormalizeProofs
