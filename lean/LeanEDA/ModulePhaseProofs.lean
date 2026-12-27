import LeanEDA.ModulePortProofs
import LeanEDA.ResolverMetadata

/-!
# Actual output and equation phases

The proofs follow the production resolveOutputs/validateEquations recursions.
Each resolver call uses the actual contextual-normalizer theorem; its output is
published only after its denotation and declared width have been established.
Later resolution may append gates, so earlier outputs are transported through
prefix semantics rather than assumed unchanged by a numerical oracle.
-/
namespace LeanEDA.ModulePhaseProofs
open Backend Synth Elab SourceSizing DagProofs
open LoweringCacheProofs LoweringProofs ContextExtensionProofs
open DynamicLoweringProofs ContextualNormalizeProofs ContextualResolverProofs
open ResolverProofs ResolverMetadata

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

/-- Resolver metadata preservation entails every non-output publication frame. -/
theorem OutputFrame.of_metadata {before after : Context}
    (h : CircuitMetadata before.builder.circuit after.builder.circuit) :
    OutputFrame before after :=
  ⟨h.name,h.portOrder,h.inputs,h.flops,h.initialValues⟩

theorem outputContext_sized {types : TypeEnv} {ctx : Context}
    (h : BindingsSized types ctx) (name : String) (bus : Bus) :
    BindingsSized types (outputContext ctx name bus) := h

/-- The output loop publishes one correctly named, correctly sized and
semantically correct port for each output declaration, in declaration order.
Preexisting output ports are retained exactly; no correctness assumption about
those older ports is needed for the newly produced-port theorem. -/
theorem resolveOutputs_correct {types : TypeEnv} {env : InputEnv} {world : Context}
    (model : SizedDesign types env world) (inputs states : Array Bool)
    (signals : List Signal)
    (signalTypes : ∀ d ∈ signals, d.width = (types d.name).width)
    {before after : Context}
    (inv : DynamicInv inputs states env before) (normal : NormInv types env before)
    (frame : SourceFrame world before) (sized : BindingsSized types before)
    (run : resolveOutputs signals before = .ok ((),after)) :
    PhaseResult types inputs states env before after ∧ BindingsSized types after ∧
      OutputFrame before after ∧
      ∃ produced : List Port,
        after.builder.circuit.outputs.toList = before.builder.circuit.outputs.toList ++ produced ∧
        OutputPortsMatch signals produced ∧ PortsDenote inputs states env after produced := by
  induction signals generalizing before after with
  | nil =>
    change Except.ok ((),before) = .ok ((),after) at run
    cases run
    refine ⟨PhaseResult.refl inv normal,sized,OutputFrame.refl _,[],?_,?_,PortsDenote.nil _ _ _ _⟩
    · simp
    · exact List.Forall₂.nil
  | cons d rest ih =>
    have tailTypes : ∀ signal ∈ rest, signal.width = (types signal.name).width :=
      fun signal hs => signalTypes signal (List.mem_cons_of_mem _ hs)
    by_cases hd : d.dir == some .output
    · rw [resolveOutputs] at run
      simp only [hd,if_true] at run
      obtain ⟨bus,resolved,hresolve,hrest⟩ := bind_success (resolve d.name) _ run
      obtain ⟨token,published,hpublish,htail⟩ :=
        bind_success (publishOutput d.name bus) _ hrest
      cases token
      have resolvedMeaning := resolve_contextual_correct model inputs states d.name
        inv normal frame hresolve
      obtain ⟨metadata,resolvedSized⟩ := resolve_metadata_sized model inputs states d.name
        inv normal frame sized hresolve
      have publishedResult := publishOutput_correct d.name bus resolvedMeaning.inv
        resolvedMeaning.admissible resolvedMeaning.denotes hpublish
      have publishedSized : BindingsSized types published := by
        rw [publishOutput_success d.name bus hpublish]
        exact outputContext_sized resolvedSized _ _
      have resolvedPhase : PhaseResult types inputs states env before resolved :=
        ⟨resolvedMeaning.inv,resolvedMeaning.admissible,resolvedMeaning.grows,resolvedMeaning.source⟩
      have headPhase := resolvedPhase.trans publishedResult.1
      obtain ⟨tailPhase,tailSized,tailFrame,produced,tailOutputs,tailMatches,tailMeaning⟩ :=
        ih tailTypes publishedResult.1.inv publishedResult.1.normal
          (frame.trans headPhase.source) publishedSized htail
      refine ⟨headPhase.trans tailPhase,tailSized,
        ((OutputFrame.of_metadata metadata).trans publishedResult.2.1).trans tailFrame,
        ⟨d.name,bus⟩ :: produced,?_,?_,?_⟩
      · rw [tailOutputs,publishedResult.2.2.1,metadata.outputs]
        simp only [List.append_assoc,List.singleton_append]
      · unfold OutputPortsMatch at tailMatches ⊢
        simp only [List.filter_cons,hd,if_true]
        refine List.Forall₂.cons ⟨rfl,?_⟩ tailMatches
        exact (resolvedSized d.name bus (resolve_publishes d.name hresolve)).trans
          (signalTypes d (by simp)).symm
      · intro port hp
        rcases List.mem_cons.mp hp with hp | hp
        · subst port
          exact publishedResult.2.2.2.of_prefix tailPhase.grows
        · exact tailMeaning port hp
    · simp only [resolveOutputs,hd,if_false,state_bind_run,state_pure_run] at run
      obtain ⟨tailPhase,tailSized,tailFrame,produced,tailOutputs,tailMatches,tailMeaning⟩ :=
        ih tailTypes inv normal frame sized run
      refine ⟨tailPhase,tailSized,tailFrame,produced,tailOutputs,?_,tailMeaning⟩
      simpa only [OutputPortsMatch,List.filter_cons,hd,if_false] using tailMatches

/-- A source equation was actually visited by the validation phase: the call
succeeded at a context between the phase's entry and exit graph prefixes. -/
def EquationsVisited (equations : List Equation) (before after : Context) : Prop :=
  ∀ equation ∈ equations, ∃ start finish bus,
    ContextPrefix before start ∧ resolve equation.name start = .ok (bus,finish) ∧
      ContextPrefix finish after

/-- The production validation loop resolves every equation, including internal
ones not reached from any output. It preserves all output-port metadata and the
semantic/width invariants while allowing the graph and Word table to grow. -/
theorem validateEquations_correct {types : TypeEnv} {env : InputEnv} {world : Context}
    (model : SizedDesign types env world) (inputs states : Array Bool)
    (equations : List Equation) {before after : Context}
    (inv : DynamicInv inputs states env before) (normal : NormInv types env before)
    (frame : SourceFrame world before) (sized : BindingsSized types before)
    (run : validateEquations equations before = .ok ((),after)) :
    PhaseResult types inputs states env before after ∧ BindingsSized types after ∧
      CircuitMetadata before.builder.circuit after.builder.circuit ∧
      EquationsVisited equations before after := by
  induction equations generalizing before after with
  | nil =>
    change Except.ok ((),before) = .ok ((),after) at run
    cases run
    refine ⟨PhaseResult.refl inv normal,sized,CircuitMetadata.refl _,?_⟩
    intro equation he
    simp at he
  | cons equation rest ih =>
    rw [validateEquations] at run
    obtain ⟨bus,resolved,hresolve,htail⟩ := bind_success (resolve equation.name) _ run
    have resolvedMeaning := resolve_contextual_correct model inputs states equation.name
      inv normal frame hresolve
    obtain ⟨metadata,resolvedSized⟩ := resolve_metadata_sized model inputs states equation.name
      inv normal frame sized hresolve
    have resolvedPhase : PhaseResult types inputs states env before resolved :=
      ⟨resolvedMeaning.inv,resolvedMeaning.admissible,resolvedMeaning.grows,resolvedMeaning.source⟩
    obtain ⟨tailPhase,tailSized,tailMetadata,tailVisited⟩ :=
      ih resolvedMeaning.inv resolvedMeaning.admissible (frame.trans resolvedMeaning.source)
        resolvedSized htail
    refine ⟨resolvedPhase.trans tailPhase,tailSized,metadata.trans tailMetadata,?_⟩
    intro item hi
    rcases List.mem_cons.mp hi with hi | hi
    · subst item
      exact ⟨before,resolved,bus,ContextPrefix.refl _,hresolve,tailPhase.grows⟩
    · obtain ⟨start,finish,value,hstart,hcall,hfinish⟩ := tailVisited item hi
      exact ⟨start,finish,value,resolvedMeaning.grows.trans hstart,hcall,hfinish⟩

/-- Correct already-published outputs remain correct after all equations have
been checked, even when validation compiles additional unused logic. -/
theorem validateEquations_preserves_outputs {types : TypeEnv} {env : InputEnv} {world : Context}
    (model : SizedDesign types env world) (inputs states : Array Bool)
    (equations : List Equation) {before after : Context}
    (inv : DynamicInv inputs states env before) (normal : NormInv types env before)
    (frame : SourceFrame world before) (sized : BindingsSized types before)
    (outputs : PortsDenote inputs states env before before.builder.circuit.outputs.toList)
    (run : validateEquations equations before = .ok ((),after)) :
    PortsDenote inputs states env after after.builder.circuit.outputs.toList := by
  obtain ⟨result,_,metadata,_⟩ := validateEquations_correct model inputs states equations
    inv normal frame sized run
  rw [metadata.outputs]
  exact outputs.of_prefix result.grows

end LeanEDA.ModulePhaseProofs
