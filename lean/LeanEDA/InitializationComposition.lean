import LeanEDA.InputInitializationSemantics

/-! Composition of the real production initializer and public lazy resolver.
These lemmas expose actual success boundaries; they do not assert unconditional success or
identify the complete runDesign tail with the single-signal resolver. -/
namespace LeanEDA.InitializationComposition
open Backend Synth Elab SourceSizing DagProofs BackendWordProofs
open BackendBusProofs LoweringProofs LoweringCacheProofs ContextExtensionProofs DynamicLoweringProofs
open ContextualNormalizeProofs ContextualResolverProofs InitializationMaps

/-- Execute the same initializer used by runDesign, then the actual public
resolver. Its initial state can be the actual synthesizeDetailed cold context. -/
def initializeAndResolve (name : String) : S Bus := do
  initializeDesign
  resolve name

theorem initializeAndResolve_success (name : String) {before after : Context} {out : Bus}
    (run : initializeAndResolve name before = .ok (out,after)) :
    ∃ initialized, initializeDesign before = .ok ((),initialized) ∧
      resolve name initialized = .ok (out,after) := by
  unfold initializeAndResolve at run
  obtain ⟨token, initialized, hinit, hresolve⟩ := bind_success initializeDesign _ run
  cases token
  exact ⟨initialized,hinit,hresolve⟩

/-- Any successful complete production run actually passed this initializer.
The remaining state/output/equation/check phases are not proved by this lemma. -/
theorem runDesign_initialization_success {before after : Context} {circuit : Circuit}
    (run : runDesign before = .ok (circuit,after)) :
    ∃ initialized, initializeDesign before = .ok ((),initialized) := by
  unfold runDesign at run
  obtain ⟨entry, read, hget, rest⟩ := bind_success (get : S Context) _ run
  change Except.ok (before,before) = Except.ok (entry,read) at hget
  cases hget
  obtain ⟨token, initialized, hinit, _⟩ := bind_success initializeDesign _ rest
  cases token
  exact ⟨initialized,hinit⟩

/-- Once actual initialization establishes the two semantic invariants, the
original-array source model suffices for the existing public resolver theorem. -/
theorem initialized_resolver_correct {design : Design} {types : TypeEnv} {env : InputEnv}
    (model : DesignSourceModel types env design) (inputs states : Array Bool)
    {initialized after : Context} {out : Bus} (name : String)
    (declarations : initialized.declarations = declarationMap design)
    (equations : initialized.equations = equationMap design)
    (dynamic : DynamicInv inputs states env initialized)
    (normal : NormInv types env initialized)
    (run : resolve name initialized = .ok (out,after)) :
    DynamicLowered (NormInv types env) inputs states env initialized after
      out.width out (env out.width name) := by
  exact resolve_contextual_correct (model.toSizedDesign_of_maps declarations equations)
    inputs states name dynamic normal (SourceFrame.refl _) run

open InputInitialization

/-- The real cold initializer discharges all graph, input-binding and empty-cache
premises; only original-array source equations and direct input agreement remain. -/
theorem initializeAndResolve_correct (design : Design) (options : Synth.Options)
    {types : TypeEnv} {env : InputEnv} (model : DesignSourceModel types env design)
    (inputs states : Array Bool)
    (agree : InputsAgree inputs env design.signals.toList 0) (name : String)
    {after : Context} {out : Bus}
    (run : initializeAndResolve name (initialContext design options) = .ok (out,after)) :
    ∃ initialized, initializeDesign (initialContext design options) = .ok ((),initialized) ∧
      DynamicLowered (NormInv types env) inputs states env initialized after
        out.width out (env out.width name) := by
  obtain ⟨initialized,hinit,hresolve⟩ := initializeAndResolve_success name run
  have frame := initializeDesign_frame hinit
  have dynamic := initializeDesign_dynamicInv design options inputs states env agree hinit
  have normal : NormInv types env initialized := by
    rw [initializeDesign_success hinit]
    exact inputContext_normInv design options types env
  exact ⟨initialized,hinit,initialized_resolver_correct model inputs states name
    frame.source.declarations frame.source.equations dynamic normal hresolve⟩

theorem cold_resolver_value (design : Design) (options : Synth.Options)
    {types : TypeEnv} {env : InputEnv} (model : DesignSourceModel types env design)
    (inputs states : Array Bool)
    (agree : InputsAgree inputs env design.signals.toList 0) (name : String)
    {after : Context} {out : Bus}
    (run : initializeAndResolve name (initialContext design options) = .ok (out,after)) :
    busWord out.width out (contextValues inputs states after) = env out.width name := by
  obtain ⟨_,_,result⟩ := initializeAndResolve_correct design options model inputs states agree name run
  exact result.denotes.correct

/-- A successful full production run reaches an initialization state with every
resolver entry invariant established from source-level obligations. This is a
prefix theorem; subsequent state/output/equation phases are separate obligations. -/
theorem runDesign_initialization_invariants (design : Design) (options : Synth.Options)
    {types : TypeEnv} {env : InputEnv} (model : DesignSourceModel types env design)
    (inputs states : Array Bool)
    (agree : InputsAgree inputs env design.signals.toList 0)
    {after : Context} {circuit : Circuit}
    (run : runDesign (initialContext design options) = .ok (circuit,after)) :
    ∃ initialized, initializeDesign (initialContext design options) = .ok ((),initialized) ∧
      SizedDesign types env initialized ∧ DynamicInv inputs states env initialized ∧
      NormInv types env initialized := by
  obtain ⟨initialized,hinit⟩ := runDesign_initialization_success run
  have frame := initializeDesign_frame hinit
  refine ⟨initialized,hinit,
    model.toSizedDesign_of_maps frame.source.declarations frame.source.equations,
    initializeDesign_dynamicInv design options inputs states env agree hinit,?_⟩
  rw [initializeDesign_success hinit]
  exact inputContext_normInv design options types env

end LeanEDA.InitializationComposition
