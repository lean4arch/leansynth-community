import LeanEDA.BackendMetadata
import LeanEDA.ContextualResolverProofs

/-! Circuit metadata and declaration-width preservation through the actual
contextual resolver. The source model and semantic cache hypotheses are the
same explicit hypotheses used by the value theorem. -/
namespace LeanEDA.ResolverMetadata
open Backend Synth Elab DagProofs BackendWordProofs BackendBusProofs
open LoweringCacheProofs LoweringProofs WordDagSemantics
open ContextExtensionProofs DynamicLoweringProofs ResolverProofs
open SourceSizing ContextualNormalizeProofs ContextualResolverProofs

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

/-- Every currently bound signal has the independent declared source width. -/
def BindingsSized (types : TypeEnv) (ctx : Context) : Prop :=
  ∀ (name : String) (bus : Bus), ctx.values[name]? = some bus →
    bus.width = (types name).width

theorem BindingsSized.empty (types : TypeEnv) (ctx : Context)
    (empty : ctx.values = {}) : BindingsSized types ctx := by
  intro name bus lookup
  rw [empty] at lookup
  simp at lookup

theorem BindingsSized.of_values {types : TypeEnv} {before after : Context}
    (sized : BindingsSized types before) (same : after.values = before.values) :
    BindingsSized types after := by
  intro name bus lookup
  rw [same] at lookup
  exact sized name bus lookup

theorem BindingsSized.publish {types : TypeEnv} {ctx : Context}
    (sized : BindingsSized types ctx) (name : String) (bus : Bus)
    (width : bus.width = (types name).width) :
    BindingsSized types (publishValue ctx name bus) := by
  intro query value lookup
  change (ctx.values.insert name bus)[query]? = some value at lookup
  by_cases eq : name = query
  · subst query
    simp only [Std.HashMap.getElem?_insert_self] at lookup
    cases lookup
    exact width
  · have old : ctx.values[query]? = some value := by
      simpa only [Std.HashMap.getElem?_insert, beq_iff_eq, eq, if_false] using lookup
    exact sized query value old

theorem liftBuild_metadata_sized (action : Build α)
    (keeps : Keeps builderMetadata action) {types : TypeEnv}
    {before after : Context} {out : α}
    (sized : BindingsSized types before)
    (run : liftBuild action before = .ok (out,after)) :
    CircuitMetadata before.builder.circuit after.builder.circuit ∧ BindingsSized types after := by
  obtain ⟨builder,ha,rfl⟩ := liftBuild_success action run
  exact ⟨(metadata_iff _ _).mp (keeps ha),sized⟩

def InputMetadataSized (types : TypeEnv) (inputs states : Array Bool)
    (env : InputEnv) (world : Context) (input : String → S Bus) : Prop :=
  ∀ (name : String) {before after : Context} {bus : Bus},
    DynamicInv inputs states env before → NormInv types env before →
    SourceFrame world before → BindingsSized types before →
    input name before = .ok (bus,after) →
    CircuitMetadata before.builder.circuit after.builder.circuit ∧ BindingsSized types after

/-- Actual Word lowering preserves interface metadata and source binding widths,
including recursively resolved input names and all primitive emitters. -/
theorem lowerWordWith_metadata_sized (types : TypeEnv) (inputs states : Array Bool)
    (env : InputEnv) (world : Context) (input : String → S Bus)
    (hinput : InputCorrect (NormInv types env) inputs states env world input)
    (hmetadata : InputMetadataSized types inputs states env world input) (fuel : Nat) :
    ∀ {width : Nat} (expr : WordIR.Expr width) {before after : Context} {out : Bus},
      DynamicInv inputs states env before → NormInv types env before →
      SourceFrame world before → RefsBelow before.words.size expr →
      BindingsSized types before → lowerWordWith input fuel expr before = .ok (out,after) →
      CircuitMetadata before.builder.circuit after.builder.circuit ∧ BindingsSized types after := by
  have semantic := lowerWordWith_dynamic (NormInv types env)
    (normInv_resolverClosed types env).toAdmissibleClosed inputs states env world input hinput
  induction fuel with
  | zero =>
    intro width expr before after out _ _ _ _ _ run
    simp only [lowerWordWith,state_throw_run] at run
    contradiction
  | succ fuel ih =>
    intro width expr before after out inv normal frame scope sized run
    cases expr with
    | input width name =>
      rw [lowerWordWith] at run
      obtain ⟨bus,mid,ha,rest⟩ := bind_success (input name) _ run
      have result := hmetadata name inv normal frame sized ha
      by_cases hw : bus.width = width
      · simp only [hw,ne_eq,not_true_eq_false,if_false,state_pure_run] at rest
        cases rest
        exact result
      · simp [hw,state_throw_run,state_map_run] at rest
    | ref width id =>
      obtain ⟨node,hn,_,_,hit | miss⟩ := lowerWordWith_ref_success input fuel width id run
      · obtain ⟨_,rfl⟩ := hit
        exact ⟨CircuitMetadata.refl _,sized⟩
      · obtain ⟨mid,_,ha,rfl⟩ := miss
        have scopeNode := (inv.topological id node hn).mono node.expr
          (Nat.le_of_lt (word_lookup_bound hn))
        have child := ih node.expr inv normal frame scopeNode sized ha
        exact ⟨child.1,child.2⟩
    | const value =>
      change Except.ok (literal width value.toNat,before) = .ok (out,after) at run
      cases run
      exact ⟨CircuitMetadata.refl _,sized⟩
    | resize sign a =>
      rw [lowerWordWith] at run
      obtain ⟨bus,ha,rfl⟩ := map_success (fun bus => signedResize bus width sign)
        (lowerWordWith input fuel a) run
      exact ih a inv normal frame scope sized ha
    | extract offset a =>
      rw [lowerWordWith] at run
      obtain ⟨bus,ha,rfl⟩ := map_success
        (fun (bus : Bus) => resize (Bus.ofArray (bus.bits.extract offset (offset+width))) width)
        (lowerWordWith input fuel a) run
      exact ih a inv normal frame scope sized ha
    | concat hi lo =>
      rw [lowerWordWith] at run
      obtain ⟨high,mid,ha,rest⟩ := bind_success (lowerWordWith input fuel hi) _ run
      obtain ⟨low,hb,rfl⟩ := map_success
        (fun (low : Bus) => Bus.ofArray (low.bits ++ high.bits))
        (lowerWordWith input fuel lo) rest
      have first := ih hi inv normal frame scope.1 sized ha
      have firstSemantic := semantic fuel hi inv normal frame scope.1 ha
      have second := ih lo firstSemantic.inv firstSemantic.admissible
        (frame.trans firstSemantic.source)
        (scope.2.mono lo firstSemantic.grows.words.size_le) first.2 hb
      exact ⟨first.1.trans second.1,second.2⟩
    | unary op a =>
      rw [lowerWordWith] at run
      obtain ⟨bus,mid,ha,hbuild⟩ := bind_success (lowerWordWith input fuel a) _ run
      have first := ih a inv normal frame scope sized ha
      have built := liftBuild_metadata_sized _ (compileUnary_keeps op width bus) first.2 hbuild
      exact ⟨first.1.trans built.1,built.2⟩
    | binary op a b =>
      rw [lowerWordWith] at run
      obtain ⟨abus,amid,ha,rest⟩ := bind_success (lowerWordWith input fuel a) _ run
      obtain ⟨bbus,bmid,hb,hbuild⟩ := bind_success (lowerWordWith input fuel b) _ rest
      have first := ih a inv normal frame scope.1 sized ha
      have firstSemantic := semantic fuel a inv normal frame scope.1 ha
      have second := ih b firstSemantic.inv firstSemantic.admissible
        (frame.trans firstSemantic.source)
        (scope.2.mono b firstSemantic.grows.words.size_le) first.2 hb
      have built := liftBuild_metadata_sized _ (compileBinary_keeps op abus bbus) second.2 hbuild
      exact ⟨first.1.trans (second.1.trans built.1),built.2⟩
    | compare op signed a b =>
      rw [lowerWordWith] at run
      obtain ⟨abus,amid,ha,rest⟩ := bind_success (lowerWordWith input fuel a) _ run
      obtain ⟨bbus,bmid,hb,hbuild⟩ := bind_success (lowerWordWith input fuel b) _ rest
      have first := ih a inv normal frame scope.1 sized ha
      have firstSemantic := semantic fuel a inv normal frame scope.1 ha
      have second := ih b firstSemantic.inv firstSemantic.admissible
        (frame.trans firstSemantic.source)
        (scope.2.mono b firstSemantic.grows.words.size_le) first.2 hb
      have built := liftBuild_metadata_sized _ (compileCompare_keeps op signed abus bbus) second.2 hbuild
      exact ⟨first.1.trans (second.1.trans built.1),built.2⟩
    | reduce op a =>
      rw [lowerWordWith] at run
      obtain ⟨bus,mid,ha,hbuild⟩ := bind_success (lowerWordWith input fuel a) _ run
      have first := ih a inv normal frame scope sized ha
      have built := liftBuild_metadata_sized _ (compileReduce_keeps op bus) first.2 hbuild
      exact ⟨first.1.trans built.1,built.2⟩
    | shift left arithmetic a b =>
      rw [lowerWordWith] at run
      obtain ⟨abus,amid,ha,rest⟩ := bind_success (lowerWordWith input fuel a) _ run
      obtain ⟨bbus,bmid,hb,hbuild⟩ := bind_success (lowerWordWith input fuel b) _ rest
      have first := ih a inv normal frame scope.1 sized ha
      have firstSemantic := semantic fuel a inv normal frame scope.1 ha
      have second := ih b firstSemantic.inv firstSemantic.admissible
        (frame.trans firstSemantic.source)
        (scope.2.mono b firstSemantic.grows.words.size_le) first.2 hb
      have built := liftBuild_metadata_sized _ (compileShift_keeps left arithmetic abus bbus) second.2 hbuild
      exact ⟨first.1.trans (second.1.trans built.1),built.2⟩
    | mux c a b =>
      rw [lowerWordWith] at run
      obtain ⟨cbus,cmid,hc,rest⟩ := bind_success (lowerWordWith input fuel c) _ run
      obtain ⟨abus,amid,ha,rest⟩ := bind_success (lowerWordWith input fuel a) _ rest
      obtain ⟨bbus,bmid,hb,hbuild⟩ := bind_success (lowerWordWith input fuel b) _ rest
      have first := ih c inv normal frame scope.1 sized hc
      have firstSemantic := semantic fuel c inv normal frame scope.1 hc
      have secondScope := scope.2.1.mono a firstSemantic.grows.words.size_le
      have secondFrame := frame.trans firstSemantic.source
      have second := ih a firstSemantic.inv firstSemantic.admissible secondFrame secondScope first.2 ha
      have secondSemantic := semantic fuel a firstSemantic.inv firstSemantic.admissible
        secondFrame secondScope ha
      have third := ih b secondSemantic.inv secondSemantic.admissible
        (secondFrame.trans secondSemantic.source)
        (scope.2.2.mono b (firstSemantic.grows.words.trans secondSemantic.grows.words).size_le)
        second.2 hb
      have built := liftBuild_metadata_sized _ (select_keeps cbus.bits[0]! abus bbus) third.2 hbuild
      exact ⟨first.1.trans (second.1.trans (third.1.trans built.1)),built.2⟩

/-- The source-fragment normalization theorem also retains the entire Builder
and all signal bindings. These structural facts are used independently of value equality. -/
theorem contextual_normalizer_frame {types : TypeEnv} {env : InputEnv} {world : Context}
    (model : SizedDesign types env world) (inputs states : Array Bool)
    (name : String) (declaration : Signal) (equation : Equation)
    {before after : Context} {word : WordIR.Word}
    (hd : before.declarations[name]? = some declaration)
    (he : before.equations[name]? = some equation) (hc : equation.clock.isSome = false)
    (inv : DynamicInv inputs states env before) (normal : NormInv types env before)
    (frame : SourceFrame world before)
    (run : (normalize equation.rhs declaration.width) before = .ok (word,after)) :
    UniformAddProofs.NormFrame before after := by
  have hdWorld : world.declarations[name]? = some declaration := by
    rw [← frame.declarations]
    exact hd
  have heWorld : world.equations[name]? = some equation := by
    rw [← frame.equations]
    exact he
  obtain ⟨expr,hrhs,_⟩ := model.equations name declaration equation hdWorld heWorld hc
  rw [hrhs] at run
  exact (normalizeWith_source types defaultNormalizeFuel env expr declaration.width none
    (by rw [frame.declarations]; exact model.declarations) normal inv.topological run).frame

theorem resolveCached_metadata_sized {types : TypeEnv} {env : InputEnv} {world : Context}
    (inputs states : Array Bool) (missing : String → S Bus)
    (correct : InputMetadataSized types inputs states env world missing) :
    InputMetadataSized types inputs states env world (resolveCached missing) := by
  intro name before after bus inv normal frame sized run
  simp only [resolveCached,state_bind_run,state_get_run] at run
  cases hb : before.values[name]? with
  | none =>
    rw [hb] at run
    exact correct name inv normal frame sized run
  | some value =>
    rw [hb] at run
    change Except.ok (value,before) = Except.ok (bus,after) at run
    cases run
    exact ⟨CircuitMetadata.refl _,sized⟩

theorem resolveMissingWith_metadata_sized {types : TypeEnv} {env : InputEnv} {world : Context}
    (model : SizedDesign types env world) (inputs states : Array Bool) (input : String → S Bus)
    (hinput : InputCorrect (NormInv types env) inputs states env world input)
    (hmetadata : InputMetadataSized types inputs states env world input) :
    InputMetadataSized types inputs states env world
      (resolveMissingWith (fun e w => normalize e w) input) := by
  intro name before after out inv normal frame sized run
  obtain ⟨declaration,equation,word,normalized,lowered,bus,hd,_,he,hclock,hn,hl,rfl,rfl⟩ :=
    resolveMissingWith_success (fun e w => normalize e w) input name run
  have markInv := inv.withVisiting (before.visiting.insert name)
  have markNormal := (normInv_resolverClosed types env).mark before name normal
  have markFrame := frame.trans (mark_source before name)
  have nf := contextual_normalizer_frame model inputs states name declaration equation
    (before := markVisiting before name) hd he hclock markInv markNormal markFrame hn
  have normalizedResult := contextual_normalizer_correct model inputs states name declaration equation
    (before := markVisiting before name) hd he hclock markInv markNormal markFrame hn
  have ns : BindingsSized types normalized := sized.of_values nf.values
  have result := lowerWordWith_metadata_sized types inputs states env world input
    hinput hmetadata defaultLowerFuel word.expr normalizedResult.inv normalizedResult.admissible
    (markFrame.trans normalizedResult.source) normalizedResult.refsBelow ns hl
  have hdWorld : world.declarations[name]? = some declaration := by
    rw [← frame.declarations]
    exact hd
  have width : declaration.width = (types name).width :=
    congrArg WordIR.Ty.width (model.declarations name declaration hdWorld)
  refine ⟨?_,result.2.publish name _ ((resize_width _ _).trans width)⟩
  have first : CircuitMetadata before.builder.circuit normalized.builder.circuit := by
    rw [nf.builder]
    exact CircuitMetadata.refl _
  exact first.trans result.1

theorem resolveWith_metadata_sized {types : TypeEnv} {env : InputEnv} {world : Context}
    (model : SizedDesign types env world) (inputs states : Array Bool) (fuel : Nat) :
    InputMetadataSized types inputs states env world (resolveWith fuel) := by
  induction fuel with
  | zero =>
    intro name before after out _ _ _ _ run
    simp only [resolveWith,state_throw_run] at run
    contradiction
  | succ fuel ih =>
    intro name before after out inv normal frame sized run
    rw [resolveWith] at run
    exact resolveCached_metadata_sized inputs states _
      (resolveMissingWith_metadata_sized model inputs states (resolveWith fuel)
        (resolveWith_correct (NormInv types env) (normInv_resolverClosed types env)
          inputs states env world (contextual_normalizer_correct model inputs states) fuel) ih)
      name inv normal frame sized run

/-- Actual public resolution retains every circuit metadata field and preserves
the declaration width of every named binding. -/
theorem resolve_metadata_sized {types : TypeEnv} {env : InputEnv} {world : Context}
    (model : SizedDesign types env world) (inputs states : Array Bool) (name : String)
    {before after : Context} {out : Bus}
    (dynamic : DynamicInv inputs states env before) (normal : NormInv types env before)
    (frame : SourceFrame world before) (sized : BindingsSized types before)
    (run : resolve name before = .ok (out,after)) :
    CircuitMetadata before.builder.circuit after.builder.circuit ∧ BindingsSized types after := by
  apply resolveCached_metadata_sized inputs states resolveMissing ?_ name
    dynamic normal frame sized run
  unfold resolveMissing
  exact resolveMissingWith_metadata_sized model inputs states (resolveWith (defaultResolveFuel-1))
    (resolveWith_correct (NormInv types env) (normInv_resolverClosed types env)
      inputs states env world (contextual_normalizer_correct model inputs states) (defaultResolveFuel-1))
    (resolveWith_metadata_sized model inputs states (defaultResolveFuel-1))

theorem resolve_declared_width {types : TypeEnv} {env : InputEnv} {world : Context}
    (model : SizedDesign types env world) (inputs states : Array Bool) (name : String)
    {before after : Context} {out : Bus}
    (dynamic : DynamicInv inputs states env before) (normal : NormInv types env before)
    (frame : SourceFrame world before) (sized : BindingsSized types before)
    (run : resolve name before = .ok (out,after)) : out.width = (types name).width :=
  (resolve_metadata_sized model inputs states name dynamic normal frame sized run).2
    name out (resolve_publishes name run)

end LeanEDA.ResolverMetadata
