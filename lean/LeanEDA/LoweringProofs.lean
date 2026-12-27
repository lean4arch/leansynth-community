import LeanEDA.LoweringSpec
import LeanEDA.BusConditionProofs

namespace LeanEDA.LoweringProofs
open Backend Synth DagProofs BackendWordProofs BackendBusProofs
open LoweringCacheProofs BusStructuralProofs


set_option maxRecDepth 10000
set_option maxHeartbeats 200000

/-- Every successful traversal of the real engine refines Word IR evaluation.
Named inputs must already be bound; reference tables and primitive feature
contracts are explicit, and the cache invariant is preserved through all calls. -/
theorem lowerWordWith_correct (features : Features) (rules : PrimitiveRules features)
    (words : Array WordIR.Word) (bindings : Std.HashMap String Bus)
    (inputs states : Array Bool) (env : InputEnv) (refs : RefEnv)
    (hdefs : TableSupported features bindings words)
    (hrefs : RefsConsistent words env refs) (fuel : Nat) :
    ∀ {width : Nat} (expr : WordIR.Expr width) {before after : Context} {out : Bus},
      StateInv words bindings inputs states env refs before →
      Supported features bindings expr →
      lowerWordWith resolve fuel expr before = .ok (out,after) →
      Lowered words bindings inputs states env refs before after width out (expr.eval env refs) := by
  induction fuel with
  | zero =>
    intro width expr before after out _ _ run
    simp only [lowerWordWith,state_throw_run] at run
    contradiction
  | succ fuel ih =>
    intro width expr before after out inv supported run
    cases expr with
    | input width name =>
      obtain ⟨bus,hb⟩ := supported
      have hb' : before.values[name]? = some bus := by rw [inv.values_eq]; exact hb
      have hd := inv.bindings name bus hb
      rw [lowerWordWith] at run
      simp only [state_bind_run,resolve_hit hb'] at run
      by_cases hw : bus.width = width
      · cases hw
        simp only [ne_eq,not_true_eq_false,if_false,state_pure_run] at run
        cases run
        exact Lowered.pure inv hd
      · simp [hw,state_throw_run,state_map_run] at run
    | ref width id =>
      obtain ⟨node,hn,hw,_,hit | miss⟩ := lowerWordWith_ref_success resolve fuel width id run
      · obtain ⟨hc,rfl⟩ := hit
        apply Lowered.pure inv
        exact inv.cache.hit (by simpa only [inv.words_eq] using hrefs) hn hw hc
      · obtain ⟨mid,_,hchild,rfl⟩ := miss
        have hn' : words[id]? = some node := by simpa only [inv.words_eq] using hn
        have hchild := ih node.expr inv (hdefs id node hn') hchild
        have hnMid := hchild.grows.words.lookup_some hn
        cases hw
        exact ⟨hchild.inv.insert id node out hnMid hchild.denotes,
          hchild.grows.trans (ContextPrefix.withLowered _ _),
          (hchild.denotes.of_prefix (ContextPrefix.withLowered _ _)).congr (hrefs id node hn').symm⟩
    | @const width value =>
      rw [lowerWordWith] at run
      change Except.ok (literal width value.toNat,before) = Except.ok (out,after) at run
      cases run
      apply Lowered.pure inv
      refine ⟨literal_width _ _,literal_bounded _ _ inv.cache.builder.size_ge_two,?_⟩
      simpa only [BitVec.ofNat_toNat,BitVec.setWidth_eq,WordIR.Expr.eval] using
        literal_value width value.toNat (contextValues inputs states before) inv.cache.zero inv.cache.one
    | @resize source width sign a =>
      rw [lowerWordWith] at run
      obtain ⟨bus,hchild,rfl⟩ := map_success (fun (bus : Bus) => signedResize bus width sign) (lowerWordWith resolve fuel a) run
      have child := ih a inv supported hchild
      refine ⟨child.inv,child.grows,⟨signedResize_width _ _ _,
        signedResize_bounded _ _ _ child.denotes.bounds
          (Nat.lt_of_lt_of_le (by decide : 0 < 2) child.inv.cache.builder.size_ge_two),?_⟩⟩
      rw [signedResize_value _ _ _ _ child.inv.cache.zero]
      rw [child.denotes.width_eq,child.denotes.correct]
      rfl
    | @extract source width offset a =>
      rw [lowerWordWith] at run
      obtain ⟨bus,hchild,rfl⟩ := map_success
        (fun (bus : Bus) => resize (Bus.ofArray (bus.bits.extract offset (offset+width))) width) (lowerWordWith resolve fuel a) run
      have child := ih a inv supported hchild
      refine ⟨child.inv,child.grows,⟨extract_width _ _ _,
        extract_bounded _ _ _ child.denotes.bounds
          (Nat.lt_of_lt_of_le (by decide : 0 < 2) child.inv.cache.builder.size_ge_two),?_⟩⟩
      rw [extract_value _ _ _ _ child.inv.cache.zero]
      rw [child.denotes.width_eq,child.denotes.correct]
      rfl
    | @concat highWidth lowWidth hi lo =>
      rw [lowerWordWith] at run
      obtain ⟨high,mid,hr,rest⟩ := bind_success (lowerWordWith resolve fuel hi) _ run
      obtain ⟨low,hl,rfl⟩ := map_success (fun (low : Bus) => Bus.ofArray (low.bits ++ high.bits)) (lowerWordWith resolve fuel lo) rest
      have highResult := ih hi inv supported.1 hr
      have lowResult := ih lo highResult.inv supported.2 hl
      have highDenotes := highResult.denotes.of_prefix lowResult.grows
      refine ⟨lowResult.inv, highResult.grows.trans lowResult.grows, ⟨?_,?_,?_⟩⟩
      · simpa only [highDenotes.width_eq,lowResult.denotes.width_eq] using concat_width high low
      · exact concat_bounded high low highDenotes.bounds lowResult.denotes.bounds
      · have h := concat_value high low (contextValues inputs states after)
        rw [highDenotes.width_eq,lowResult.denotes.width_eq,
          highDenotes.correct,lowResult.denotes.correct] at h
        exact h
    | @unary width op a =>
      rw [lowerWordWith] at run
      obtain ⟨bus,mid,hchild,hbuild⟩ := bind_success (lowerWordWith resolve fuel a) _ run
      have child := ih a inv supported.2 hchild
      obtain ⟨builder,hr,rfl⟩ := liftBuild_success _ hbuild
      have hp := rules.unary op supported.1 width bus child.inv.cache.builder
        child.denotes.width_eq child.denotes.bounds hr
      have result := lifted_emission child.inv hp
      apply (result.before child.grows).congr
      have hv := (child.denotes.of_prefix result.grows).correct
      change unaryValue op (busWord width bus _) = unaryValue op (a.eval env refs)
      rw [hv]
    | @binary width op a b =>
      rw [lowerWordWith] at run
      obtain ⟨abus,amid,ha,rest⟩ := bind_success (lowerWordWith resolve fuel a) _ run
      obtain ⟨bbus,bmid,hb,hbuild⟩ := bind_success (lowerWordWith resolve fuel b) _ rest
      have ar := ih a inv supported.2.1 ha
      have br := ih b ar.inv supported.2.2 hb
      have ad := ar.denotes.of_prefix br.grows
      obtain ⟨builder,hr,rfl⟩ := liftBuild_success _ hbuild
      have hp := rules.binary op supported.1 width abus bbus br.inv.cache.builder
        ad.width_eq br.denotes.width_eq ad.bounds br.denotes.bounds hr
      have result := lifted_emission br.inv hp
      apply (result.before (ar.grows.trans br.grows)).congr
      have av := (ad.of_prefix result.grows).correct
      have bv := (br.denotes.of_prefix result.grows).correct
      change binaryValue op (busWord width abus _) (busWord width bbus _) =
        binaryValue op (a.eval env refs) (b.eval env refs)
      rw [av,bv]
    | @compare operandWidth op signed a b =>
      rw [lowerWordWith] at run
      obtain ⟨abus,amid,ha,rest⟩ := bind_success (lowerWordWith resolve fuel a) _ run
      obtain ⟨bbus,bmid,hb,hbuild⟩ := bind_success (lowerWordWith resolve fuel b) _ rest
      have ar := ih a inv supported.2.1 ha
      have br := ih b ar.inv supported.2.2 hb
      have ad := ar.denotes.of_prefix br.grows
      obtain ⟨builder,hr,rfl⟩ := liftBuild_success _ hbuild
      have hp := rules.compare op signed supported.1 operandWidth abus bbus br.inv.cache.builder
        ad.width_eq br.denotes.width_eq ad.bounds br.denotes.bounds hr
      have result := lifted_emission br.inv hp
      apply (result.before (ar.grows.trans br.grows)).congr
      have av := (ad.of_prefix result.grows).correct
      have bv := (br.denotes.of_prefix result.grows).correct
      change compareValue op signed (busWord operandWidth abus _) (busWord operandWidth bbus _) =
        compareValue op signed (a.eval env refs) (b.eval env refs)
      rw [av,bv]
    | @reduce operandWidth op a =>
      rw [lowerWordWith] at run
      obtain ⟨bus,mid,hchild,hbuild⟩ := bind_success (lowerWordWith resolve fuel a) _ run
      have child := ih a inv supported.2 hchild
      obtain ⟨builder,hr,rfl⟩ := liftBuild_success _ hbuild
      have hp := rules.reduce op supported.1 operandWidth bus child.inv.cache.builder
        child.denotes.width_eq child.denotes.bounds hr
      have result := lifted_emission child.inv hp
      apply (result.before child.grows).congr
      have hv := (child.denotes.of_prefix result.grows).correct
      change reduceValue op (busWord operandWidth bus _) = reduceValue op (a.eval env refs)
      rw [hv]
    | @shift width amountWidth left arithmetic a b =>
      rw [lowerWordWith] at run
      obtain ⟨abus,amid,ha,rest⟩ := bind_success (lowerWordWith resolve fuel a) _ run
      obtain ⟨bbus,bmid,hb,hbuild⟩ := bind_success (lowerWordWith resolve fuel b) _ rest
      have ar := ih a inv supported.2.1 ha
      have br := ih b ar.inv supported.2.2 hb
      have ad := ar.denotes.of_prefix br.grows
      obtain ⟨builder,hr,rfl⟩ := liftBuild_success _ hbuild
      have hp := rules.shift left arithmetic supported.1 width amountWidth abus bbus br.inv.cache.builder
        ad.width_eq br.denotes.width_eq ad.bounds br.denotes.bounds hr
      have result := lifted_emission br.inv hp
      apply (result.before (ar.grows.trans br.grows)).congr
      have av := (ad.of_prefix result.grows).correct
      have bv := (br.denotes.of_prefix result.grows).correct
      change shiftValue left arithmetic (busWord width abus _) (busWord amountWidth bbus _) =
        shiftValue left arithmetic (a.eval env refs) (b.eval env refs)
      rw [av,bv]
    | @mux width c a b =>
      rw [lowerWordWith] at run
      obtain ⟨cbus,cmid,hc,rest⟩ := bind_success (lowerWordWith resolve fuel c) _ run
      obtain ⟨abus,amid,ha,rest⟩ := bind_success (lowerWordWith resolve fuel a) _ rest
      obtain ⟨bbus,bmid,hb,hbuild⟩ := bind_success (lowerWordWith resolve fuel b) _ rest
      have cr := ih c inv supported.1 hc
      have ar := ih a cr.inv supported.2.1 ha
      have br := ih b ar.inv supported.2.2 hb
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
      have hm : max abus.width bbus.width = width := by rw [ad.width_eq,br.denotes.width_eq]; exact Nat.max_self _
      have hp' : BusEmission bmid.builder builder out width (fun values =>
          if values cbus.bits[0]! then busWord width abus values else busWord width bbus values) := by
        cases hm
        exact hp
      have result := lifted_emission br.inv hp' 
      apply (result.before (cr.grows.trans (ar.grows.trans br.grows))).congr
      have cv := (cd.of_prefix result.grows).correct
      have av := (ad.of_prefix result.grows).correct
      have bv := (br.denotes.of_prefix result.grows).correct
      rw [BusConditionProofs.oneBit_condition cbus (contextValues inputs states {bmid with builder := builder}) cd.width_eq,cv,av,bv]
      rfl

/-- The actual public entry point is the verified engine at its configured
budget. Its input-resolution fallback is unreachable under the bound-input scope. -/
theorem lowerWord_correct (features : Features) (rules : PrimitiveRules features)
    (words : Array WordIR.Word) (bindings : Std.HashMap String Bus)
    (inputs states : Array Bool) (env : InputEnv) (refs : RefEnv)
    (hdefs : TableSupported features bindings words)
    (hrefs : RefsConsistent words env refs) {width : Nat} (expr : WordIR.Expr width)
    {before after : Context} {out : Bus}
    (inv : StateInv words bindings inputs states env refs before)
    (supported : Supported features bindings expr)
    (run : lowerWord expr before = .ok (out,after)) :
    Lowered words bindings inputs states env refs before after width out (expr.eval env refs) :=
  lowerWordWith_correct features rules words bindings inputs states env refs hdefs hrefs
    defaultLowerFuel expr inv supported run

end LeanEDA.LoweringProofs
