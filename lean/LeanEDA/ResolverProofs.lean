import LeanEDA.DynamicLoweringProofs

/-!
# Composition of the actual lazy signal resolver

The theorem uses the actual resolveMissingWith/resolveWith definitions. Its
normalization contract is a named and explicit remaining frontend obligation:
it must prove normalized Word IR has the specified signal value independently
of the generated circuit. A concrete use must instantiate that contract.
-/
namespace LeanEDA.ResolverProofs

open Backend Synth Elab DagProofs BackendWordProofs BackendBusProofs
open LoweringCacheProofs BusStructuralProofs LoweringProofs WordDagSemantics
open ContextExtensionProofs DynamicLoweringProofs

set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def markVisiting (ctx : Context) (name : String) : Context :=
  {ctx with visiting := ctx.visiting.insert name}

def publishValue (ctx : Context) (name : String) (bus : Bus) : Context :=
  {ctx with values := ctx.values.insert name bus, visiting := ctx.visiting.erase name}

theorem mark_prefix (ctx : Context) (name : String) :
    ContextPrefix ctx (markVisiting ctx name) := ⟨Prefix.refl _,WordPrefix.refl _⟩

theorem mark_source (ctx : Context) (name : String) :
    SourceFrame ctx (markVisiting ctx name) := ⟨rfl,rfl,rfl,rfl⟩

theorem publish_prefix (ctx : Context) (name : String) (bus : Bus) :
    ContextPrefix ctx (publishValue ctx name bus) := ⟨Prefix.refl _,WordPrefix.refl _⟩

theorem publish_source (ctx : Context) (name : String) (bus : Bus) :
    SourceFrame ctx (publishValue ctx name bus) := ⟨rfl,rfl,rfl,rfl⟩

theorem publish_lookup (ctx : Context) (name : String) (bus : Bus) :
    (publishValue ctx name bus).values[name]? = some bus := by
  simp [publishValue]

structure ResolverClosed (admissible : Context → Prop) : Prop extends AdmissibleClosed admissible where
  mark : ∀ ctx name, admissible ctx → admissible (markVisiting ctx name)
  publish : ∀ ctx name bus, admissible ctx → admissible (publishValue ctx name bus)

structure Normalized (admissible : Context → Prop) (inputs states : Array Bool)
    (env : InputEnv) (before after : Context) (name : String) (width : Nat)
    (word : WordIR.Word) : Prop where
  inv : DynamicInv inputs states env after
  admissible : admissible after
  grows : ContextPrefix before after
  source : SourceFrame before after
  refsBelow : RefsBelow after.words.size word.expr
  meaning : BitVec.ofNat width (word.expr.eval env (wordRefs env after.words)).toNat = env width name

/-- The source equations define the environment; normalization must preserve
those definitions. This condition is not automatically true for arbitrary
frontend caches or arbitrary RTL, and is not asserted as an axiom. -/
def NormalizerCorrect (admissible : Context → Prop) (inputs states : Array Bool)
    (env : InputEnv) (world : Context) (normalizer : RTL.Expr → Nat → S WordIR.Word) : Prop :=
  ∀ (name : String) (declaration : Signal) (equation : Equation)
    {before after : Context} {word : WordIR.Word},
    before.declarations[name]? = some declaration →
    before.equations[name]? = some equation → equation.clock.isSome = false →
    DynamicInv inputs states env before → admissible before → SourceFrame world before →
    normalizer equation.rhs declaration.width before = .ok (word,after) →
    Normalized admissible inputs states env before after name declaration.width word

theorem resolveMissingWith_run (normalizer : RTL.Expr → Nat → S WordIR.Word)
    (input : String → S Bus) (name : String) (ctx : Context) :
    resolveMissingWith normalizer input name ctx =
      match ctx.declarations[name]? with
      | none => .error s!"unknown signal '{name}'"
      | some declaration =>
        if ctx.visiting.contains name then .error s!"combinational cycle involving '{name}'"
        else match ctx.equations[name]? with
          | none => .error s!"reachable undriven signal '{name}'"
          | some equation =>
            if equation.clock.isSome then .error s!"state '{name}' was not preallocated"
            else match normalizer equation.rhs declaration.width (markVisiting ctx name) with
              | .error error => .error error
              | .ok (word,normalized) =>
                match lowerWordWith input defaultLowerFuel word.expr normalized with
                | .error error => .error error
                | .ok (bus,lowered) =>
                  let resized := resize bus declaration.width
                  .ok (resized,publishValue lowered name resized) := by
  simp only [resolveMissingWith,decl,state_bind_run,state_get_run,state_pure_run,
    state_throw_run,state_modify_run,state_map_run]
  cases hd : ctx.declarations[name]? with
  | none => rfl
  | some declaration =>
    simp only
    cases hv : ctx.visiting.contains name with
    | true => simp [hd,hv,state_bind_run,state_throw_run,state_pure_run,state_get_run,state_map_run]
    | false =>
      simp only [hv,Bool.false_eq_true,if_false]
      cases he : ctx.equations[name]? with
      | none => simp [hd,hv,he,state_bind_run,state_throw_run,state_pure_run,state_get_run,state_map_run]
      | some equation =>
        simp only
        cases hc : equation.clock.isSome with
        | true => simp [hd,hv,he,hc,state_bind_run,state_throw_run,state_pure_run,state_get_run,state_map_run]
        | false =>
          simp only [hd,hv,he,hc,Bool.false_eq_true,if_false,state_bind_run,state_modify_run,
            state_pure_run,state_get_run,state_map_run,markVisiting,publishValue]
          split <;> simp_all only []
          split <;> simp_all only []

theorem resolveMissingWith_success (normalizer : RTL.Expr → Nat → S WordIR.Word)
    (input : String → S Bus) (name : String) {before after : Context} {out : Bus}
    (run : resolveMissingWith normalizer input name before = .ok (out,after)) :
    ∃ declaration equation word normalized lowered bus,
      before.declarations[name]? = some declaration ∧
      before.visiting.contains name = false ∧
      before.equations[name]? = some equation ∧ equation.clock.isSome = false ∧
      normalizer equation.rhs declaration.width (markVisiting before name) = .ok (word,normalized) ∧
      lowerWordWith input defaultLowerFuel word.expr normalized = .ok (bus,lowered) ∧
      out = resize bus declaration.width ∧
      after = publishValue lowered name (resize bus declaration.width) := by
  rw [resolveMissingWith_run] at run
  cases hd : before.declarations[name]? with
  | none => simp [hd] at run
  | some declaration =>
    rw [hd] at run
    cases hv : before.visiting.contains name with
    | true => simp [hv] at run
    | false =>
      simp only [hv,Bool.false_eq_true,if_false] at run
      cases he : before.equations[name]? with
      | none => simp [he] at run
      | some equation =>
        rw [he] at run
        cases hc : equation.clock.isSome with
        | true => simp [hc] at run
        | false =>
          simp only [hc,Bool.false_eq_true,if_false] at run
          cases hn : normalizer equation.rhs declaration.width (markVisiting before name) with
          | error error => simp [hn] at run
          | ok result =>
            rcases result with ⟨word,normalized⟩
            rw [hn] at run
            dsimp only at run
            cases hl : lowerWordWith input defaultLowerFuel word.expr normalized with
            | error error => simp [hl] at run
            | ok result =>
              rcases result with ⟨bus,lowered⟩
              rw [hl] at run
              dsimp only at run
              cases run
              exact ⟨declaration,equation,word,normalized,lowered,bus,
                rfl,rfl,rfl,hc,hn,hl,rfl,rfl⟩

/-- Every successful unresolved-signal step really publishes its returned bus. -/
theorem resolveMissingWith_publishes (normalizer : RTL.Expr → Nat → S WordIR.Word)
    (input : String → S Bus) (name : String) {before after : Context} {out : Bus}
    (run : resolveMissingWith normalizer input name before = .ok (out,after)) :
    after.values[name]? = some out := by
  obtain ⟨declaration,_,_,_,lowered,bus,_,_,_,_,_,_,rfl,rfl⟩ :=
    resolveMissingWith_success normalizer input name run
  exact publish_lookup lowered name (resize bus declaration.width)

theorem resolveCached_publishes (missing : String → S Bus) (name : String)
    (hm : ∀ {before after : Context} {out : Bus},
      missing name before = .ok (out,after) → after.values[name]? = some out)
    {before after : Context} {out : Bus}
    (run : resolveCached missing name before = .ok (out,after)) :
    after.values[name]? = some out := by
  simp only [resolveCached,state_bind_run,state_get_run] at run
  cases hb : before.values[name]? with
  | none =>
    rw [hb] at run
    exact hm run
  | some bus =>
    rw [hb] at run
    change Except.ok (bus,before) = Except.ok (out,after) at run
    cases run
    exact hb

theorem resolve_publishes (name : String) {before after : Context} {out : Bus}
    (run : resolve name before = .ok (out,after)) : after.values[name]? = some out := by
  apply resolveCached_publishes resolveMissing name _ run
  intro before after out hm
  exact resolveMissingWith_publishes (fun e w => normalize e w)
    (resolveWith (defaultResolveFuel-1)) name hm

/-- Public resolution of the same name after success returns the identical bus
and context, so the complete resolver allocates no further nodes on this hit. -/
theorem resolve_warm_after_success (name : String) {before after : Context} {out : Bus}
    (run : resolve name before = .ok (out,after)) :
    resolve name after = .ok (out,after) :=
  resolve_hit (resolve_publishes name run)

theorem resolveCached_correct (admissible : Context → Prop) (inputs states : Array Bool)
    (env : InputEnv) (world : Context) (missing : String → S Bus)
    (hm : InputCorrect admissible inputs states env world missing) :
    InputCorrect admissible inputs states env world (resolveCached missing) := by
  intro name before after bus inv hadm frame run
  simp only [resolveCached,state_bind_run,state_get_run] at run
  cases hb : before.values[name]? with
  | none =>
    rw [hb] at run
    exact hm name inv hadm frame run
  | some value =>
    rw [hb] at run
    change Except.ok (value,before) = Except.ok (bus,after) at run
    cases run
    exact DynamicLowered.pure inv hadm (inv.bindings name _ hb)

theorem resolveMissingWith_correct (admissible : Context → Prop)
    (closed : ResolverClosed admissible) (inputs states : Array Bool) (env : InputEnv)
    (world : Context) (normalizer : RTL.Expr → Nat → S WordIR.Word)
    (input : String → S Bus)
    (hnormalizer : NormalizerCorrect admissible inputs states env world normalizer)
    (hinput : InputCorrect admissible inputs states env world input) :
    InputCorrect admissible inputs states env world (resolveMissingWith normalizer input) := by
  intro name before after out inv hadm frame run
  obtain ⟨declaration,equation,word,normalized,lowered,bus,hd,_,he,hclock,hn,hl,rfl,rfl⟩ :=
    resolveMissingWith_success normalizer input name run
  have markInv : DynamicInv inputs states env (markVisiting before name) :=
    inv.withVisiting _
  have normalizedResult := hnormalizer name declaration equation
    (before := markVisiting before name) (after := normalized) (word := word) hd he hclock markInv
    (closed.mark _ _ hadm) (frame.trans (mark_source before name)) hn
  have result := lowerWordWith_dynamic admissible closed.toAdmissibleClosed inputs states env
    world input hinput defaultLowerFuel word.expr normalizedResult.inv
    normalizedResult.admissible
    (frame.trans ((mark_source before name).trans normalizedResult.source))
    normalizedResult.refsBelow hl
  let resized := resize bus declaration.width
  have resizedDenotes : BusDenotes inputs states lowered declaration.width resized
      (env declaration.width name) := by
    refine ⟨resize_width _ _,resize_bounded _ _ result.denotes.bounds
      (Nat.lt_of_lt_of_le (by decide : 0 < 2) result.inv.cache.builder.size_ge_two),?_⟩
    rw [resize_unsigned_value _ _ _ result.inv.cache.zero]
    rw [result.denotes.width_eq,result.denotes.correct]
    simpa only [Int.ofNat_eq_coe,BitVec.ofInt_natCast] using normalizedResult.meaning
  have resizedOwn : BusDenotes inputs states lowered resized.width resized
      (env resized.width name) := by
    have hw : resized.width = declaration.width := resize_width _ _
    rw [hw]
    exact resizedDenotes
  have finalInv := result.inv.bind name resized resizedOwn (lowered.visiting.erase name)
  refine ⟨finalInv,closed.publish _ _ _ result.admissible,
    (mark_prefix before name).trans (normalizedResult.grows.trans
      (result.grows.trans (publish_prefix lowered name resized))),
    (mark_source before name).trans (normalizedResult.source.trans
      (result.source.trans (publish_source lowered name resized))),?_⟩
  exact resizedOwn.of_prefix (publish_prefix lowered name resized)

/-- Fuel induction discharges the recursive resolver callback using the same
normalization obligation at each reached source equation. -/
theorem resolveWith_correct (admissible : Context → Prop)
    (closed : ResolverClosed admissible) (inputs states : Array Bool) (env : InputEnv)
    (world : Context)
    (hnormalizer : NormalizerCorrect admissible inputs states env world (fun e w => normalize e w))
    (fuel : Nat) : InputCorrect admissible inputs states env world (resolveWith fuel) := by
  induction fuel with
  | zero =>
    intro name before after bus _ _ _ run
    simp only [resolveWith,state_throw_run] at run
    contradiction
  | succ fuel ih =>
    exact resolveCached_correct admissible inputs states env world _
      (resolveMissingWith_correct admissible closed inputs states env world _ _ hnormalizer ih)

theorem resolve_correct (admissible : Context → Prop)
    (closed : ResolverClosed admissible) (inputs states : Array Bool) (env : InputEnv)
    (world : Context)
    (hnormalizer : NormalizerCorrect admissible inputs states env world (fun e w => normalize e w)) :
    InputCorrect admissible inputs states env world resolve := by
  unfold resolve
  apply resolveCached_correct admissible inputs states env world resolveMissing
  unfold resolveMissing
  exact resolveMissingWith_correct admissible closed inputs states env world
    (fun e w => normalize e w) (resolveWith (defaultResolveFuel-1)) hnormalizer
    (resolveWith_correct admissible closed inputs states env world hnormalizer (defaultResolveFuel-1))

/-- The public lowering entry now admits real lazy signal resolution and
table/name growth, provided actual frontend normalization has been justified. -/
theorem lowerWord_resolving (admissible : Context → Prop)
    (closed : ResolverClosed admissible) (inputs states : Array Bool) (env : InputEnv)
    (world : Context)
    (hnormalizer : NormalizerCorrect admissible inputs states env world (fun e w => normalize e w))
    {width : Nat} (expr : WordIR.Expr width) {before after : Context} {out : Bus}
    (inv : DynamicInv inputs states env before) (hadm : admissible before)
    (frame : SourceFrame world before) (scope : RefsBelow before.words.size expr)
    (run : lowerWord expr before = .ok (out,after)) :
    DynamicLowered admissible inputs states env before after width out
      (expr.eval env (wordRefs env before.words)) :=
  lowerWordWith_dynamic admissible closed.toAdmissibleClosed inputs states env world resolve
    (resolve_correct admissible closed inputs states env world hnormalizer) defaultLowerFuel
    expr inv hadm frame scope run

end LeanEDA.ResolverProofs
