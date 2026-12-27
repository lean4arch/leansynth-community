import LeanEDA.ContextExtensionProofs
import LeanEDA.BusConditionProofs

/-!
# Actual lowering with a resolver that can extend words and names

The callback may normalize and synthesize further signals. The theorem
maintains graph/word prefixes, recomputes reference semantics from the current
word table, and preserves a separate frontend admissibility invariant. The
callback contract is explicit and must be discharged for a concrete resolver;
it is not an axiom about that resolver.
-/
namespace LeanEDA.DynamicLoweringProofs

open Backend Synth DagProofs BackendWordProofs BackendBusProofs
open LoweringCacheProofs BusStructuralProofs LoweringProofs WordDagSemantics
open ContextExtensionProofs

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

/-- The source design and its declaration/equation interpretation stay fixed
while generated graphs, word tables and name bindings grow. -/
structure SourceFrame (before after : Context) : Prop where
  design : after.design = before.design
  options : after.options = before.options
  declarations : after.declarations = before.declarations
  equations : after.equations = before.equations

theorem SourceFrame.refl (ctx : Context) : SourceFrame ctx ctx := ⟨rfl,rfl,rfl,rfl⟩

theorem SourceFrame.trans {a b c : Context} (ab : SourceFrame a b)
    (bc : SourceFrame b c) : SourceFrame a c :=
  ⟨bc.design.trans ab.design, bc.options.trans ab.options,
    bc.declarations.trans ab.declarations, bc.equations.trans ab.equations⟩

/-- Structural closure needed by lowering's own two state mutations. A frontend
memo/type invariant can depend on its tables while ignoring generated gates. -/
structure AdmissibleClosed (admissible : Context → Prop) : Prop where
  builder : ∀ ctx builder, admissible ctx → admissible {ctx with builder := builder}
  lowered : ∀ ctx lowered, admissible ctx → admissible {ctx with lowered := lowered}

structure DynamicLowered (admissible : Context → Prop) (inputs states : Array Bool)
    (env : InputEnv) (before after : Context) (width : Nat) (bus : Bus)
    (value : BitVec width) : Prop where
  inv : DynamicInv inputs states env after
  admissible : admissible after
  grows : ContextPrefix before after
  source : SourceFrame before after
  denotes : BusDenotes inputs states after width bus value

theorem DynamicLowered.pure {admissible : Context → Prop} {inputs states : Array Bool}
    {env : InputEnv} {ctx : Context} {width : Nat} {bus : Bus} {value : BitVec width}
    (h : DynamicInv inputs states env ctx) (ha : admissible ctx)
    (hb : BusDenotes inputs states ctx width bus value) :
    DynamicLowered admissible inputs states env ctx ctx width bus value :=
  ⟨h,ha,ContextPrefix.refl _,SourceFrame.refl _,hb⟩

theorem DynamicLowered.before {admissible : Context → Prop} {inputs states : Array Bool}
    {env : InputEnv} {first before after : Context} {width : Nat} {bus : Bus}
    {value : BitVec width}
    (h : DynamicLowered admissible inputs states env before after width bus value)
    (p : ContextPrefix first before) (s : SourceFrame first before) :
    DynamicLowered admissible inputs states env first after width bus value :=
  ⟨h.inv,h.admissible,p.trans h.grows,s.trans h.source,h.denotes⟩

theorem DynamicLowered.congr {admissible : Context → Prop} {inputs states : Array Bool}
    {env : InputEnv} {before after : Context} {width : Nat} {bus : Bus}
    {a b : BitVec width}
    (h : DynamicLowered admissible inputs states env before after width bus a)
    (he : a = b) : DynamicLowered admissible inputs states env before after width bus b := by
  cases he
  exact h

def InputCorrect (admissible : Context → Prop) (inputs states : Array Bool)
    (env : InputEnv) (world : Context) (input : String → S Bus) : Prop :=
  ∀ (name : String) {before after : Context} {bus : Bus},
    DynamicInv inputs states env before → admissible before → SourceFrame world before →
    input name before = .ok (bus,after) →
    DynamicLowered admissible inputs states env before after bus.width bus (env bus.width name)

theorem dynamicInv_insertLowered {inputs states : Array Bool} {env : InputEnv}
    {ctx : Context} (h : DynamicInv inputs states env ctx)
    (id : Nat) (node : WordIR.Word) (bus : Bus) (hn : ctx.words[id]? = some node)
    (hb : BusDenotes inputs states ctx node.width bus
      (node.expr.eval env (wordRefs env ctx.words))) :
    DynamicInv inputs states env {ctx with lowered := ctx.lowered.insert id bus} := by
  refine ⟨h.topological,h.cache.insert id node bus hn hb,?_⟩
  intro name value hv
  exact (h.bindings name value hv).of_prefix (ContextPrefix.withLowered _ _)

theorem dynamic_lifted_emission {admissible : Context → Prop}
    (closed : AdmissibleClosed admissible) {inputs states : Array Bool} {env : InputEnv}
    {before : Context} {builder : Builder} {out : Bus} {width : Nat}
    {meaning : (Wire → Bool) → BitVec width}
    (h : DynamicInv inputs states env before) (ha : admissible before)
    (hp : BusEmission before.builder builder out width meaning) :
    DynamicLowered admissible inputs states env before {before with builder := builder}
      width out (meaning (contextValues inputs states {before with builder := builder})) := by
  have result := lifted_emission h.toFixed hp
  exact ⟨h.after_lowered result,closed.builder _ _ ha,result.grows,
    ⟨rfl,rfl,rfl,rfl⟩,result.denotes⟩

/-- All constructors of the real lowerWordWith, with a source-correct callback
that is allowed to extend the Word DAG, name bindings and frontend memo state. -/
theorem lowerWordWith_dynamic (admissible : Context → Prop)
    (closed : AdmissibleClosed admissible) (inputs states : Array Bool) (env : InputEnv)
    (world : Context) (input : String → S Bus)
    (hinput : InputCorrect admissible inputs states env world input) (fuel : Nat) :
    ∀ {width : Nat} (expr : WordIR.Expr width) {before after : Context} {out : Bus},
      DynamicInv inputs states env before → admissible before → SourceFrame world before →
      RefsBelow before.words.size expr →
      lowerWordWith input fuel expr before = .ok (out,after) →
      DynamicLowered admissible inputs states env before after width out
        (expr.eval env (wordRefs env before.words)) := by
  induction fuel with
  | zero =>
    intro width expr before after out _ _ _ _ run
    simp only [lowerWordWith,state_throw_run] at run
    contradiction
  | succ fuel ih =>
    intro width expr before after out inv hadm frame scope run
    cases expr with
    | input width name =>
      rw [lowerWordWith] at run
      obtain ⟨bus,mid,hcall,rest⟩ := bind_success (input name) _ run
      have result := hinput name inv hadm frame hcall
      by_cases hw : bus.width = width
      · cases hw
        simp only [ne_eq,not_true_eq_false,if_false,state_pure_run] at rest
        cases rest
        exact result
      · simp [hw,state_throw_run,state_map_run] at rest
    | ref width id =>
      obtain ⟨node,hn,hw,_,hit | miss⟩ := lowerWordWith_ref_success input fuel width id run
      · obtain ⟨hc,rfl⟩ := hit
        apply DynamicLowered.pure inv hadm
        exact inv.cache.hit (wordRefs_consistent env _ inv.topological) hn hw hc
      · obtain ⟨mid,_,hchild,rfl⟩ := miss
        have hscope := (inv.topological id node hn).mono node.expr
          (Nat.le_of_lt (word_lookup_bound hn))
        have child := ih node.expr inv hadm frame hscope hchild
        have hnMid := child.grows.words.lookup_some hn
        have hmeaning := eval_of_wordPrefix env child.grows.words node.expr hscope
        have hd := child.denotes.congr hmeaning.symm
        cases hw
        refine ⟨dynamicInv_insertLowered child.inv id node out hnMid hd,
          closed.lowered _ _ child.admissible,
          child.grows.trans (ContextPrefix.withLowered _ _),
          child.source.trans ⟨rfl,rfl,rfl,rfl⟩,?_⟩
        exact (child.denotes.of_prefix (ContextPrefix.withLowered _ _)).congr
          (wordRefs_consistent env before.words inv.topological id node hn).symm
    | @const width value =>
      rw [lowerWordWith] at run
      change Except.ok (literal width value.toNat,before) = Except.ok (out,after) at run
      cases run
      apply DynamicLowered.pure inv hadm
      refine ⟨literal_width _ _,literal_bounded _ _ inv.cache.builder.size_ge_two,?_⟩
      simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq,WordIR.Expr.eval] using
        literal_value width value.toNat (contextValues inputs states before) inv.cache.zero inv.cache.one
    | @resize source width sign a =>
      rw [lowerWordWith] at run
      obtain ⟨bus,hchild,rfl⟩ := map_success (fun (bus : Bus) => signedResize bus width sign) (lowerWordWith input fuel a) run
      have child := ih a inv hadm frame scope hchild
      refine ⟨child.inv,child.admissible,child.grows,child.source,⟨signedResize_width _ _ _,
        signedResize_bounded _ _ _ child.denotes.bounds
          (Nat.lt_of_lt_of_le (by decide : 0 < 2) child.inv.cache.builder.size_ge_two),?_⟩⟩
      rw [signedResize_value _ _ _ _ child.inv.cache.zero]
      rw [child.denotes.width_eq,child.denotes.correct]
      rfl
    | @extract source width offset a =>
      rw [lowerWordWith] at run
      obtain ⟨bus,hchild,rfl⟩ := map_success
        (fun (bus : Bus) => resize (Bus.ofArray (bus.bits.extract offset (offset+width))) width) (lowerWordWith input fuel a) run
      have child := ih a inv hadm frame scope hchild
      refine ⟨child.inv,child.admissible,child.grows,child.source,⟨extract_width _ _ _,
        extract_bounded _ _ _ child.denotes.bounds
          (Nat.lt_of_lt_of_le (by decide : 0 < 2) child.inv.cache.builder.size_ge_two),?_⟩⟩
      rw [extract_value _ _ _ _ child.inv.cache.zero]
      rw [child.denotes.width_eq,child.denotes.correct]
      rfl
    | @concat highWidth lowWidth hi lo =>
      rw [lowerWordWith] at run
      obtain ⟨high,mid,hr,rest⟩ := bind_success (lowerWordWith input fuel hi) _ run
      obtain ⟨low,hl,rfl⟩ := map_success (fun (low : Bus) => Bus.ofArray (low.bits ++ high.bits)) (lowerWordWith input fuel lo) rest
      have highResult := ih hi inv hadm frame scope.1 hr
      have lowResult := (ih lo highResult.inv highResult.admissible (frame.trans highResult.source)
        (scope.2.mono lo highResult.grows.words.size_le) hl).congr
        (eval_of_wordPrefix env highResult.grows.words lo scope.2)
      have highDenotes := highResult.denotes.of_prefix lowResult.grows
      refine ⟨lowResult.inv,lowResult.admissible,highResult.grows.trans lowResult.grows,
        highResult.source.trans lowResult.source,⟨?_,?_,?_⟩⟩
      · simpa only [highDenotes.width_eq,lowResult.denotes.width_eq] using concat_width high low
      · exact concat_bounded high low highDenotes.bounds lowResult.denotes.bounds
      · have h := concat_value high low (contextValues inputs states after)
        rw [highDenotes.width_eq,lowResult.denotes.width_eq,
          highDenotes.correct,lowResult.denotes.correct] at h
        exact h
    | @unary width op a =>
      rw [lowerWordWith] at run
      obtain ⟨bus,mid,hchild,hbuild⟩ := bind_success (lowerWordWith input fuel a) _ run
      have child := ih a inv hadm frame scope hchild
      obtain ⟨builder,hr,rfl⟩ := liftBuild_success _ hbuild
      have hp := verifiedPrimitiveRules.unary op rfl width bus child.inv.cache.builder
        child.denotes.width_eq child.denotes.bounds hr
      have result := dynamic_lifted_emission closed child.inv child.admissible hp
      apply (result.before child.grows child.source).congr
      have hv := (child.denotes.of_prefix result.grows).correct
      change unaryValue op (busWord width bus _) = unaryValue op (a.eval env (wordRefs env before.words))
      rw [hv]
    | @binary width op a b =>
      rw [lowerWordWith] at run
      obtain ⟨abus,amid,ha,rest⟩ := bind_success (lowerWordWith input fuel a) _ run
      obtain ⟨bbus,bmid,hb,hbuild⟩ := bind_success (lowerWordWith input fuel b) _ rest
      have ar := ih a inv hadm frame scope.1 ha
      have br := (ih b ar.inv ar.admissible (frame.trans ar.source)
        (scope.2.mono b ar.grows.words.size_le) hb).congr
        (eval_of_wordPrefix env ar.grows.words b scope.2)
      have ad := ar.denotes.of_prefix br.grows
      obtain ⟨builder,hr,rfl⟩ := liftBuild_success _ hbuild
      have hp := verifiedPrimitiveRules.binary op rfl width abus bbus br.inv.cache.builder
        ad.width_eq br.denotes.width_eq ad.bounds br.denotes.bounds hr
      have result := dynamic_lifted_emission closed br.inv br.admissible hp
      apply (result.before (ar.grows.trans br.grows) (ar.source.trans br.source)).congr
      have av := (ad.of_prefix result.grows).correct
      have bv := (br.denotes.of_prefix result.grows).correct
      change binaryValue op (busWord width abus _) (busWord width bbus _) =
        binaryValue op (a.eval env (wordRefs env before.words)) (b.eval env (wordRefs env before.words))
      rw [av,bv]
    | @compare operandWidth op signed a b =>
      rw [lowerWordWith] at run
      obtain ⟨abus,amid,ha,rest⟩ := bind_success (lowerWordWith input fuel a) _ run
      obtain ⟨bbus,bmid,hb,hbuild⟩ := bind_success (lowerWordWith input fuel b) _ rest
      have ar := ih a inv hadm frame scope.1 ha
      have br := (ih b ar.inv ar.admissible (frame.trans ar.source)
        (scope.2.mono b ar.grows.words.size_le) hb).congr
        (eval_of_wordPrefix env ar.grows.words b scope.2)
      have ad := ar.denotes.of_prefix br.grows
      obtain ⟨builder,hr,rfl⟩ := liftBuild_success _ hbuild
      have hp := verifiedPrimitiveRules.compare op signed rfl operandWidth abus bbus br.inv.cache.builder
        ad.width_eq br.denotes.width_eq ad.bounds br.denotes.bounds hr
      have result := dynamic_lifted_emission closed br.inv br.admissible hp
      apply (result.before (ar.grows.trans br.grows) (ar.source.trans br.source)).congr
      have av := (ad.of_prefix result.grows).correct
      have bv := (br.denotes.of_prefix result.grows).correct
      change compareValue op signed (busWord operandWidth abus _) (busWord operandWidth bbus _) =
        compareValue op signed (a.eval env (wordRefs env before.words)) (b.eval env (wordRefs env before.words))
      rw [av,bv]
    | @reduce operandWidth op a =>
      rw [lowerWordWith] at run
      obtain ⟨bus,mid,hchild,hbuild⟩ := bind_success (lowerWordWith input fuel a) _ run
      have child := ih a inv hadm frame scope hchild
      obtain ⟨builder,hr,rfl⟩ := liftBuild_success _ hbuild
      have hp := verifiedPrimitiveRules.reduce op rfl operandWidth bus child.inv.cache.builder
        child.denotes.width_eq child.denotes.bounds hr
      have result := dynamic_lifted_emission closed child.inv child.admissible hp
      apply (result.before child.grows child.source).congr
      have hv := (child.denotes.of_prefix result.grows).correct
      change reduceValue op (busWord operandWidth bus _) = reduceValue op (a.eval env (wordRefs env before.words))
      rw [hv]
    | @shift width amountWidth left arithmetic a b =>
      rw [lowerWordWith] at run
      obtain ⟨abus,amid,ha,rest⟩ := bind_success (lowerWordWith input fuel a) _ run
      obtain ⟨bbus,bmid,hb,hbuild⟩ := bind_success (lowerWordWith input fuel b) _ rest
      have ar := ih a inv hadm frame scope.1 ha
      have br := (ih b ar.inv ar.admissible (frame.trans ar.source)
        (scope.2.mono b ar.grows.words.size_le) hb).congr
        (eval_of_wordPrefix env ar.grows.words b scope.2)
      have ad := ar.denotes.of_prefix br.grows
      obtain ⟨builder,hr,rfl⟩ := liftBuild_success _ hbuild
      have hp := verifiedPrimitiveRules.shift left arithmetic rfl width amountWidth abus bbus br.inv.cache.builder
        ad.width_eq br.denotes.width_eq ad.bounds br.denotes.bounds hr
      have result := dynamic_lifted_emission closed br.inv br.admissible hp
      apply (result.before (ar.grows.trans br.grows) (ar.source.trans br.source)).congr
      have av := (ad.of_prefix result.grows).correct
      have bv := (br.denotes.of_prefix result.grows).correct
      change shiftValue left arithmetic (busWord width abus _) (busWord amountWidth bbus _) =
        shiftValue left arithmetic (a.eval env (wordRefs env before.words)) (b.eval env (wordRefs env before.words))
      rw [av,bv]
    | @mux width c a b =>
      rw [lowerWordWith] at run
      obtain ⟨cbus,cmid,hc,rest⟩ := bind_success (lowerWordWith input fuel c) _ run
      obtain ⟨abus,amid,ha,rest⟩ := bind_success (lowerWordWith input fuel a) _ rest
      obtain ⟨bbus,bmid,hb,hbuild⟩ := bind_success (lowerWordWith input fuel b) _ rest
      have cr := ih c inv hadm frame scope.1 hc
      have ar := (ih a cr.inv cr.admissible (frame.trans cr.source)
        (scope.2.1.mono a cr.grows.words.size_le) ha).congr
        (eval_of_wordPrefix env cr.grows.words a scope.2.1)
      have br := (ih b ar.inv ar.admissible (frame.trans (cr.source.trans ar.source))
        (scope.2.2.mono b (cr.grows.words.trans ar.grows.words).size_le) hb).congr
        (eval_of_wordPrefix env (cr.grows.words.trans ar.grows.words) b scope.2.2)
      have cd := cr.denotes.of_prefix (ar.grows.trans br.grows)
      have ad := ar.denotes.of_prefix br.grows
      have hindex : 0 < cbus.bits.size := by simp [Bus.bits,cd.width_eq]
      have hbound : cbus.bits[0]! < bmid.builder.circuit.nodes.size := by
        rw [getElem!_pos cbus.bits 0 hindex]
        exact cd.bounds _ (by simpa only [Array.mem_toList_iff] using
          Array.mem_of_getElem? (Array.getElem?_eq_getElem hindex))
      obtain ⟨builder,hr,rfl⟩ := liftBuild_success _ hbuild
      have hp := BackendBusProofs.select_bus_correct cbus.bits[0]! abus bbus
        br.inv.cache.builder hbound ad.bounds br.denotes.bounds hr
      have hm : max abus.width bbus.width = width := by
        rw [ad.width_eq,br.denotes.width_eq]
        exact Nat.max_self _
      have hp' : BusEmission bmid.builder builder out width (fun values =>
          if values cbus.bits[0]! then busWord width abus values else busWord width bbus values) := by
        cases hm
        exact hp
      have result := dynamic_lifted_emission closed br.inv br.admissible hp'
      apply (result.before (cr.grows.trans (ar.grows.trans br.grows))
        (cr.source.trans (ar.source.trans br.source))).congr
      have cv := (cd.of_prefix result.grows).correct
      have av := (ad.of_prefix result.grows).correct
      have bv := (br.denotes.of_prefix result.grows).correct
      rw [BusConditionProofs.oneBit_condition cbus
        (contextValues inputs states {bmid with builder := builder}) cd.width_eq,cv,av,bv]
      rfl

end LeanEDA.DynamicLoweringProofs
