import LeanEDA.SequentialPhases

/-! Actual explicit-initial annotation publication, kept separate from the
current-state vector. The theorem establishes the exact q/value constraints
without assuming that unspecified state bits are zero. -/
namespace LeanEDA.SequentialPhases
open Backend Synth Elab SourceSizing DagProofs
open BackendWordProofs LoweringCacheProofs LoweringProofs ContextExtensionProofs
open DynamicLoweringProofs ContextualNormalizeProofs ModulePhaseProofs
open ResolverMetadata SequentialSemantics

theorem publishInitialValue_exact (entry : Wire × Bool) (ctx : Context) :
    publishInitialValue entry ctx = .ok ((),initialValueContext ctx entry) := rfl

theorem publishInitialBits_correct {types : TypeEnv} {env : InputEnv}
    (inputs states : Array Bool) (name clockName : String) (q : Bus)
    (reset : Option (String × Bool × Nat)) (value count first : Nat)
    {before after : Context}
    (inv : DynamicInv inputs states env before) (normal : NormInv types env before)
    (sized : BindingsSized types before)
    (qMeaning : BusDenotes inputs states before q.width q (env q.width name))
    (range : first+count ≤ q.width)
    (run : publishInitialBits q value count first before = .ok ((),after)) :
    PhaseResult types inputs states env before after ∧ BindingsSized types after ∧
      StateFrame before after ∧ after.builder.circuit.flops = before.builder.circuit.flops ∧
      ∃ produced : List (Wire × Bool),
        after.builder.circuit.initialValues.toList = before.builder.circuit.initialValues.toList ++ produced ∧
        InitialsDenote inputs states env after
          (bitSpecs name q.width clockName reset (some value) first count) produced := by
  induction count generalizing first before after with
  | zero =>
    change Except.ok ((),before) = .ok ((),after) at run
    cases run
    exact ⟨PhaseResult.refl inv normal,sized,StateFrame.refl _,rfl,[],by simp,
      List.Forall₂.nil⟩
  | succ count ih =>
    simp only [publishInitialBits] at run
    obtain ⟨token,published,hp,tail⟩ := bind_success _ _ run
    cases token
    rw [publishInitialValue_exact] at hp
    cases hp
    let entry : Wire × Bool := (q.bits[first]!, (BitVec.ofNat q.width value).getLsbD first)
    let spec : StateBitSpec := ⟨name,q.width,first,clockName,reset,some value⟩
    have pp := stateMetadataContext_phase inv normal before.builder.circuit.flops
      (before.builder.circuit.initialValues.push entry)
    have ps : BindingsSized types (initialValueContext before entry) := sized
    have qm := qMeaning.of_prefix pp.grows
    have head : InitialDenotes inputs states env (initialValueContext before entry) spec entry := by
      have bound : first < q.width := by omega
      exact ⟨bus_bit_bound qm first bound,bus_bit_value qm first bound,value,rfl,rfl⟩
    obtain ⟨tp,ts,tf,flops,produced,entries,meaning⟩ :=
      ih (first+1) pp.inv pp.normal ps qm (by omega) tail
    refine ⟨pp.trans tp,ts,?_,flops,entry::produced,?_,?_⟩
    · exact (show StateFrame before (initialValueContext before entry) from
        ⟨rfl,rfl,rfl,rfl⟩).trans tf
    · rw [entries]
      change (before.builder.circuit.initialValues.push entry).toList ++ produced = _
      simp only [Array.push_toList,List.append_assoc,List.singleton_append]
    · simp only [InitialsDenote,bitSpecs,List.range'_succ,List.map_cons,
        List.filter_cons,Option.isSome_some,if_true]
      exact List.Forall₂.cons (head.of_prefix tp.grows) meaning

end LeanEDA.SequentialPhases
