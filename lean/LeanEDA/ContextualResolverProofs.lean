import LeanEDA.ContextualNormalizeProofs

/-! Connect actual context-sensitive normalization to the real lazy resolver.
Each declaration has its own width and signedness. The independent environment
is required to satisfy the source assignment equations; constructing such an
environment from an arbitrary parsed design is a separate obligation. -/
namespace LeanEDA.ContextualResolverProofs
open Synth Elab Backend LoweringCacheProofs WordDagSemantics LoweringProofs
open ContextExtensionProofs DynamicLoweringProofs ResolverProofs
open SourceSizing ContextualNormalizeProofs

structure SizedDesign (types : TypeEnv) (env : InputEnv) (world : Context) : Prop where
  declarations : DeclarationsAgree types world.declarations
  equations : ∀ (name : String) (declaration : Signal) (equation : Equation),
    world.declarations[name]? = some declaration →
    world.equations[name]? = some equation → equation.clock.isSome = false →
    ∃ expr : SourceExpr, equation.rhs = expr.rtl ∧
      expr.assign types env declaration.width = env declaration.width name

/-- The actual normalizer discharges the resolver contract for contextually
typed source equations, including final assignment truncation. -/
theorem contextual_normalizer_correct {types : TypeEnv} {env : InputEnv} {world : Context}
    (model : SizedDesign types env world) (inputs states : Array Bool) :
    NormalizerCorrect (NormInv types env) inputs states env world
      (fun expr width => normalize expr width) := by
  intro name declaration equation before after word hd he hc hinv hadm frame run
  have hdWorld : world.declarations[name]? = some declaration := by
    rw [← frame.declarations]
    exact hd
  have heWorld : world.equations[name]? = some equation := by
    rw [← frame.equations]
    exact he
  obtain ⟨expr,hrhs,hvalue⟩ := model.equations name declaration equation hdWorld heWorld hc
  rw [hrhs] at run
  have result := normalizeWith_source types defaultNormalizeFuel env expr declaration.width none
    (by rw [frame.declarations]; exact model.declarations) hadm hinv.topological run
  refine ⟨hinv.extend result.frame.prefix result.topological
      (by rw [result.frame.builder]; exact hinv.cache.builder)
      result.frame.lowered result.frame.values,
    result.inv,result.frame.prefix,result.frame.source,result.meaning.scope,?_⟩
  exact (result.meaning.assigned declaration.width).trans hvalue

/-- Public production resolver correctness with the actual contextual
normalizer, for all supported source expressions and all input values. -/
theorem resolve_contextual_correct {types : TypeEnv} {env : InputEnv} {world : Context}
    (model : SizedDesign types env world) (inputs states : Array Bool) :
    InputCorrect (NormInv types env) inputs states env world resolve :=
  resolve_correct (NormInv types env) (normInv_resolverClosed types env)
    inputs states env world (contextual_normalizer_correct model inputs states)

end LeanEDA.ContextualResolverProofs
