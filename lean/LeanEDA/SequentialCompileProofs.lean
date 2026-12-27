import LeanEDA.SequentialPhases
import LeanEDA.StateInitializationProofs
import LeanEDA.SequentialInitialProofs

/-! Semantic correctness of actual DFF-data compilation and metadata
publication. All RHSs are interpreted in one unchanged old-state environment. -/
namespace LeanEDA.SequentialPhases
open Backend Synth Elab SourceSizing DagProofs
open BackendWordProofs BackendBusProofs BusStructuralProofs BusConditionProofs
open LoweringCacheProofs LoweringProofs ContextExtensionProofs
open DynamicLoweringProofs ContextualNormalizeProofs ContextualResolverProofs
open ModulePhaseProofs ResolverMetadata ResolverProofs SequentialSemantics

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem publishFlop_run (flop : DFF) (ctx : Context) :
    publishFlop flop ctx = .ok ((),flopContext ctx flop) := rfl

theorem publishInitialValue_run (entry : Wire × Bool) (ctx : Context) :
    publishInitialValue entry ctx = .ok ((),initialValueContext ctx entry) := rfl

theorem resolveResetBit_correct {types : TypeEnv} {env : InputEnv} {world : Context}
    (model : SizedDesign types env world) (inputs states : Array Bool)
    (spec : StateBitSpec) {before after : Context} {actual : Option (Wire × Bool × Bool)}
    (inv : DynamicInv inputs states env before) (normal : NormInv types env before)
    (frame : SourceFrame world before) (sized : BindingsSized types before)
    (run : resolveResetBit spec.width spec.bit spec.reset before = .ok (actual,after)) :
    PhaseResult types inputs states env before after ∧ BindingsSized types after ∧
      CircuitMetadata before.builder.circuit after.builder.circuit ∧
      ResetDenotes inputs states env after spec actual := by
  cases hs : spec.reset with
  | none =>
    simp only [resolveResetBit,hs,state_pure_run] at run
    cases run
    exact ⟨PhaseResult.refl inv normal,sized,CircuitMetadata.refl _,by simp [ResetDenotes,hs]⟩
  | some reset =>
    rcases reset with ⟨name,high,value⟩
    simp only [resolveResetBit,hs] at run
    obtain ⟨bus,resolved,hr,rest⟩ := bind_success (resolve name) _ run
    by_cases hw : bus.width = 1
    · simp only [hw,ne_eq,not_true_eq_false,if_false,state_pure_run] at rest
      cases rest
      have sem := resolve_contextual_correct model inputs states name inv normal frame hr
      have meta := resolve_metadata_sized model inputs states name inv normal frame sized hr
      have bits : BusDenotes inputs states after 1 bus (env 1 name) := by
        rw [← hw]
        exact sem.denotes
      refine ⟨⟨sem.inv,sem.admissible,sem.grows,sem.source⟩,meta.2,meta.1,?_⟩
      simp only [ResetDenotes,hs]
      exact ⟨bus_bit_bound bits 0 (by decide),by simp,by simp,
        bus_bit_value bits 0 (by decide)⟩
    · simp [hw,state_throw_run,state_map_run] at rest

theorem checkClock_success (name : String) (bus : Bus) (old : Option Wire)
    {before after : Context} {wire : Wire}
    (run : checkClock name bus old before = .ok (wire,after)) :
    after = before ∧ wire = bus.bits[0]! ∧ bus.width = 1 ∧
      (old = none ∨ old = some wire) ∧
      ∃ inputName bit, before.builder.circuit.nodes[wire]! = .input inputName bit := by
  by_cases width : bus.width = 1
  · simp only [checkClock,width,bne_self_eq_false,Bool.false_eq_true,if_false,
      state_bind_run,state_get_run,state_pure_run] at run
    cases hn : before.builder.circuit.nodes[bus.bits[0]!]! with
    | input inputName bit =>
      simp only [hn,state_pure_run,state_bind_run] at run
      cases old with
      | none =>
        simp only [state_pure_run,state_bind_run] at run
        cases run
        exact ⟨rfl,rfl,width,Or.inl rfl,⟨inputName,bit,hn⟩⟩
      | some previous =>
        by_cases same : previous = bus.bits[0]!
        · simp only [same,bne_self_eq_false,Bool.false_eq_true,if_false,
            state_pure_run,state_bind_run] at run
          cases run
          exact ⟨rfl,rfl,width,Or.inr (congrArg some same),⟨inputName,bit,hn⟩⟩
        · simp [same,state_bind_run,state_throw_run,state_map_run] at run
    | const value => simp [hn,state_bind_run,state_throw_run,state_map_run] at run
    | state inputName bit => simp [hn,state_bind_run,state_throw_run,state_map_run] at run
    | nand a b => simp [hn,state_bind_run,state_throw_run,state_map_run] at run
  · simp [checkClock,width,state_bind_run,state_throw_run,state_map_run] at run

theorem compileFlopBits_correct {types : TypeEnv} {env next : InputEnv} {world : Context}
    (model : SizedDesign types env world) (inputs states : Array Bool)
    (name clockName : String) (q d : Bus) (clock : Wire)
    (reset : Option (String × Bool × Nat)) (initial : Option Nat)
    (count first : Nat) {before after : Context}
    (inv : DynamicInv inputs states env before) (normal : NormInv types env before)
    (frame : SourceFrame world before) (sized : BindingsSized types before)
    (qMeaning : BusDenotes inputs states before q.width q (env q.width name))
    (dMeaning : BusDenotes inputs states before q.width d (next q.width name))
    (clockBound : clock < before.builder.circuit.nodes.size)
    (clockValue : contextValues inputs states before clock = (env 1 clockName).getLsbD 0)
    (range : first+count ≤ q.width)
    (run : compileFlopBits q d clock reset count first before = .ok ((),after)) :
    PhaseResult types inputs states env before after ∧ BindingsSized types after ∧
      StateFrame before after ∧
      after.builder.circuit.initialValues = before.builder.circuit.initialValues ∧
      ∃ produced : List DFF,
        after.builder.circuit.flops.toList = before.builder.circuit.flops.toList ++ produced ∧
        BitsDenote inputs states env next after
          (bitSpecs name q.width clockName reset initial first count) produced := by
  induction count generalizing first before after with
  | zero =>
    change Except.ok ((),before) = .ok ((),after) at run
    cases run
    exact ⟨PhaseResult.refl inv normal,sized,StateFrame.refl _,rfl,[],by simp,
      List.Forall₂.nil⟩
  | succ count ih =>
    simp only [compileFlopBits] at run
    obtain ⟨actual,resolved,hr,rest⟩ := bind_success
      (resolveResetBit q.width first reset) _ run
    obtain ⟨token,published,hp,tail⟩ := bind_success
      (publishFlop {q:=q.bits[first]!,d:=d.bits[first]!,clock,asyncReset:=actual}) _ rest
    cases token
    rw [publishFlop_run] at hp
    cases hp
    let spec : StateBitSpec := ⟨name,q.width,first,clockName,reset,initial⟩
    let flop : DFF := {q:=q.bits[first]!,d:=d.bits[first]!,clock,asyncReset:=actual}
    obtain ⟨rp,rs,rm,resetMeaning⟩ :=
      resolveResetBit_correct model inputs states spec inv normal frame sized hr
    have pp := stateMetadataContext_phase rp.inv rp.normal
      (resolved.builder.circuit.flops.push flop) resolved.builder.circuit.initialValues
    have p := rp.trans pp
    have ps : BindingsSized types (flopContext resolved flop) := rs
    have qm := qMeaning.of_prefix p.grows
    have dm := dMeaning.of_prefix p.grows
    have cb := Nat.lt_of_lt_of_le clockBound p.grows.graph.size_le
    have cv := (contextValues_prefix p.grows inputs states clock clockBound).trans clockValue
    have head : BitDenotes inputs states env next (flopContext resolved flop) spec flop := by
      have bitBound : first < q.width := by omega
      refine ⟨bus_bit_bound qm first bitBound,bus_bit_bound dm first bitBound,cb,
        bus_bit_value qm first bitBound,bus_bit_value dm first bitBound,cv,?_⟩
      exact resetMeaning.of_prefix pp.grows
    obtain ⟨tp,ts,tf,ti,produced,flops,meaning⟩ :=
      ih (first+1) p.inv p.normal (frame.trans p.source) ps qm dm cb cv (by omega) tail
    refine ⟨p.trans tp,ts,?_,?_,flop::produced,?_,?_⟩
    · exact ((StateFrame.of_metadata rm).trans (by exact ⟨rfl,rfl,rfl,rfl⟩)).trans tf
    · exact ti.trans rm.initialValues
    · rw [flops]
      change (resolved.builder.circuit.flops.push flop).toList ++ produced = _
      rw [Array.push_toList,rm.flops]
      simp only [List.append_assoc,List.singleton_append]
    · simp only [bitSpecs,List.range'_succ,List.map_cons]
      exact List.Forall₂.cons (head.of_prefix tp.grows) meaning

/-- One actual clocked equation adds precisely its source-ordered DFF bits and
explicit initial annotations. All RHS values use the unchanged incoming env. -/
theorem compileClockedState_correct {types : TypeEnv} {env next : InputEnv} {world : Context}
    (model : SizedDesign types env world) (inputs states : Array Bool)
    (equation : Equation) (clockName : String) (clockBefore : Option Wire)
    (clocked : equation.clock = some clockName)
    (source : ∃ expr : SourceExpr, equation.rhs = expr.rtl ∧
      ∀ width, expr.assign types env width = next width equation.name)
    {before after : Context} {clockAfter : Option Wire}
    (inv : DynamicInv inputs states env before) (normal : NormInv types env before)
    (frame : SourceFrame world before) (sized : BindingsSized types before)
    (run : compileClockedState equation clockName clockBefore before = .ok (clockAfter,after)) :
    PhaseResult types inputs states env before after ∧ BindingsSized types after ∧
      StateFrame before after ∧
      ∃ flops : List DFF, ∃ entries : List (Wire × Bool),
        after.builder.circuit.flops.toList = before.builder.circuit.flops.toList ++ flops ∧
        after.builder.circuit.initialValues.toList =
          before.builder.circuit.initialValues.toList ++ entries ∧
        BitsDenote inputs states env next after
          (equationBits types world.declarations equation) flops ∧
        InitialsDenote inputs states env after
          (equationBits types world.declarations equation) entries := by
  rcases source with ⟨expr,rhs,value⟩
  simp only [compileClockedState] at run
  obtain ⟨q,queried,hq,r1⟩ := bind_success (resolve equation.name) _ run
  obtain ⟨clk,clockResolved,hclk,r2⟩ := bind_success (resolve clockName) _ r1
  obtain ⟨cw,clockChecked,hcheck,r3⟩ := bind_success
    (checkClock clockName clk clockBefore) _ r2
  obtain ⟨same,cwEq,clkWidth,_,_⟩ := checkClock_success clockName clk clockBefore hcheck
  subst clockChecked
  obtain ⟨word,normalized,hn,r4⟩ := bind_success (normalize equation.rhs q.width) _ r3
  obtain ⟨raw,lowered,hl,r5⟩ := bind_success (lowerWord word.expr) _ r4
  obtain ⟨token,flopped,hf,r6⟩ := bind_success
    (compileFlopBits q (resize raw q.width) cw equation.asyncReset q.width 0) _ r5
  cases token
  obtain ⟨declaration,declared,hdecl,rest⟩ := bind_success (decl equation.name) _ r6
  obtain ⟨same,lookup⟩ := StateInitialization.decl_success equation.name hdecl
  subst declared
  have qs := resolve_contextual_correct model inputs states equation.name inv normal frame hq
  have qm := resolve_metadata_sized model inputs states equation.name inv normal frame sized hq
  have qp : PhaseResult types inputs states env before queried :=
    ⟨qs.inv,qs.admissible,qs.grows,qs.source⟩
  have qWidth := resolve_declared_width model inputs states equation.name inv normal frame sized hq
  have cs := resolve_contextual_correct model inputs states clockName qp.inv qp.normal
    (frame.trans qp.source) hclk
  have cm := resolve_metadata_sized model inputs states clockName qp.inv qp.normal
    (frame.trans qp.source) qm.2 hclk
  have cp : PhaseResult types inputs states env queried clockResolved :=
    ⟨cs.inv,cs.admissible,cs.grows,cs.source⟩
  have hp := qp.trans cp
  obtain ⟨dp,ds,dm,denotes⟩ := normalize_lower_correct model inputs states expr q.width
    hp.inv hp.normal (frame.trans hp.source) cm.2 (by simpa only [rhs] using hn) hl
  have lowerPhase := hp.trans dp
  have qMeaning := qs.denotes.of_prefix (cp.grows.trans dp.grows)
  have dMeaning : BusDenotes inputs states lowered q.width (resize raw q.width)
      (next q.width equation.name) := by
    rw [← value q.width]
    exact denotes
  have clockMeaning : BusDenotes inputs states clockResolved 1 clk (env 1 clockName) := by
    rw [← clkWidth]
    exact cs.denotes
  have clockMeaning' := clockMeaning.of_prefix dp.grows
  have cb : cw < lowered.builder.circuit.nodes.size := by
    rw [cwEq]
    exact bus_bit_bound clockMeaning' 0 (by decide)
  have cv : contextValues inputs states lowered cw = (env 1 clockName).getLsbD 0 := by
    rw [cwEq]
    exact bus_bit_value clockMeaning' 0 (by decide)
  obtain ⟨fp,fs,ff,fi,flops,flopList,flopMeaning⟩ :=
    compileFlopBits_correct model inputs states equation.name clockName q (resize raw q.width)
      cw equation.asyncReset (initialOf world.declarations equation.name) q.width 0
      lowerPhase.inv lowerPhase.normal (frame.trans lowerPhase.source) ds
      qMeaning dMeaning cb cv (by omega) hf
  have allPhase := lowerPhase.trans fp
  have initial : initialOf world.declarations equation.name = declaration.init := by
    unfold initialOf
    rw [← (frame.trans allPhase.source).declarations,lookup]
    rfl
  have tail : PhaseResult types inputs states env flopped after ∧ BindingsSized types after ∧
      StateFrame flopped after ∧ after.builder.circuit.flops = flopped.builder.circuit.flops ∧
      ∃ entries : List (Wire × Bool),
        after.builder.circuit.initialValues.toList =
          flopped.builder.circuit.initialValues.toList ++ entries ∧
        InitialsDenote inputs states env after
          (bitSpecs equation.name q.width clockName equation.asyncReset
            (initialOf world.declarations equation.name) 0 q.width) entries := by
    cases hi : declaration.init with
    | none =>
      simp only [hi,state_bind_run,state_pure_run] at rest
      cases rest
      refine ⟨PhaseResult.refl allPhase.inv allPhase.normal,fs,StateFrame.refl _,rfl,
        [],by simp,?_⟩
      simp [InitialsDenote,bitSpecs,initial,hi]
    | some initValue =>
      simp only [hi] at rest
      obtain ⟨token,finished,hinit,ret⟩ := bind_success
        (publishInitialBits q initValue q.width 0) _ rest
      cases token
      simp only [state_pure_run] at ret
      cases ret
      obtain ⟨ip,is,ifr,iflops,entries,entryList,entryMeaning⟩ :=
        publishInitialBits_correct inputs states equation.name clockName q equation.asyncReset
          initValue q.width 0 allPhase.inv allPhase.normal fs
          (qMeaning.of_prefix fp.grows) (by omega) hinit
      refine ⟨ip,is,ifr,iflops,entries,entryList,?_⟩
      simpa only [initial,hi] using entryMeaning
  obtain ⟨ip,is,ifr,iflops,entries,entryList,entryMeaning⟩ := tail
  have metadata := (qm.1.trans cm.1).trans dm
  have specs : equationBits types world.declarations equation =
      bitSpecs equation.name q.width clockName equation.asyncReset
        (initialOf world.declarations equation.name) 0 q.width := by
    simp only [equationBits,clocked,bitSpecs,qWidth,List.range_eq_range']
  refine ⟨allPhase.trans ip,is,((StateFrame.of_metadata metadata).trans ff).trans ifr,
    flops,entries,?_,?_,?_,?_⟩
  · rw [iflops,flopList,metadata.flops]
  · rw [entryList,fi,metadata.initialValues]
  · rw [specs]
    exact flopMeaning.of_prefix ip.grows
  · rw [specs]
    exact entryMeaning

/-- Actual sequential compilation composes every clocked equation while
retaining one old-state interpretation across arbitrary interdependent RHSs. -/
theorem compileStates_correct {types : TypeEnv} {env next : InputEnv} {world : Context}
    (model : SizedDesign types env world) (inputs states : Array Bool)
    (equations : List Equation) (clocked : ClockedModel types env next equations)
    (clockBefore : Option Wire) {before after : Context} {clockAfter : Option Wire}
    (inv : DynamicInv inputs states env before) (normal : NormInv types env before)
    (frame : SourceFrame world before) (sized : BindingsSized types before)
    (run : compileStates equations clockBefore before = .ok (clockAfter,after)) :
    PhaseResult types inputs states env before after ∧ BindingsSized types after ∧
      StateFrame before after ∧
      ∃ flops : List DFF, ∃ entries : List (Wire × Bool),
        after.builder.circuit.flops.toList = before.builder.circuit.flops.toList ++ flops ∧
        after.builder.circuit.initialValues.toList =
          before.builder.circuit.initialValues.toList ++ entries ∧
        BitsDenote inputs states env next after
          (stateBits types world.declarations equations) flops ∧
        InitialsDenote inputs states env after
          (stateBits types world.declarations equations) entries := by
  induction equations generalizing before after clockBefore clockAfter with
  | nil =>
    change Except.ok (clockBefore,before) = .ok (clockAfter,after) at run
    cases run
    exact ⟨PhaseResult.refl inv normal,sized,StateFrame.refl _,[],[],by simp,by simp,
      List.Forall₂.nil,List.Forall₂.nil⟩
  | cons equation rest ih =>
    have tailModel : ClockedModel types env next rest := by
      intro eq member hclock
      exact clocked eq (List.mem_cons_of_mem _ member) hclock
    cases hc : equation.clock with
    | none =>
      simp only [compileStates,hc,state_bind_run,state_pure_run] at run
      have result := ih tailModel clockBefore inv normal frame sized run
      simpa only [stateBits,List.flatMap_cons,equationBits,hc,List.nil_append] using result
    | some clockName =>
      simp only [compileStates,hc] at run
      obtain ⟨middleClock,middle,headRun,tailRun⟩ := bind_success
        (compileClockedState equation clockName clockBefore) _ run
      have source := clocked equation (by simp) (by simp [hc])
      obtain ⟨hp,hs,hf,headFlops,headEntries,hflops,hentries,hmeaning,hinit⟩ :=
        compileClockedState_correct model inputs states equation clockName clockBefore hc source
          inv normal frame sized headRun
      obtain ⟨tp,ts,tf,tailFlops,tailEntries,tflops,tentries,tmeaning,tinit⟩ :=
        ih tailModel middleClock hp.inv hp.normal (frame.trans hp.source) hs tailRun
      refine ⟨hp.trans tp,ts,hf.trans tf,headFlops++tailFlops,headEntries++tailEntries,
        ?_,?_,?_,?_⟩
      · rw [tflops,hflops,List.append_assoc]
      · rw [tentries,hentries,List.append_assoc]
      · exact (hmeaning.of_prefix tp.grows).append tmeaning
      · exact (hinit.of_prefix tp.grows).append tinit

end LeanEDA.SequentialPhases
