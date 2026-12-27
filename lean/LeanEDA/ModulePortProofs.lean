import LeanEDA.ContextualResolverProofs

/-!
# Output-port publication in the production synthesis state

Output correctness is measured against an independent named source environment.
Publication modifies only the output-port array; it neither allocates a gate nor
assumes anything about a generated output's value.  Old port values are carried
forward by the already-proved graph-prefix semantics.
-/
namespace LeanEDA.ModulePhaseProofs
open Backend Synth Elab SourceSizing DagProofs
open LoweringCacheProofs LoweringProofs ContextExtensionProofs
open DynamicLoweringProofs ContextualNormalizeProofs ContextualResolverProofs

/-- Output names in the exact order visited by the production output loop. -/
def outputNames (signals : List Signal) : List String :=
  (signals.filter (fun d => d.dir == some .output)).map Signal.name

/-- Every declared output has exactly one published port, with the same name
and declared width, in the original declaration order. -/
def OutputPortsMatch (signals : List Signal) (ports : List Port) : Prop :=
  List.Forall₂ (fun declaration port =>
    port.name = declaration.name ∧ port.bus.width = declaration.width)
    (signals.filter (fun d => d.dir == some .output)) ports

theorem OutputPortsMatch.names {signals : List Signal} {ports : List Port}
    (h : OutputPortsMatch signals ports) : ports.map Port.name = outputNames signals := by
  unfold OutputPortsMatch at h
  unfold outputNames
  generalize signals.filter (fun d => d.dir == some .output) = declarations at h ⊢
  induction h with
  | nil => rfl
  | @cons declaration port declarations ports relation rest ih =>
    simp only [List.map_cons, relation.1, ih]

/-- A port's value is specified by the independent source environment. -/
def PortDenotes (inputs states : Array Bool) (env : InputEnv)
    (ctx : Context) (port : Port) : Prop :=
  BusDenotes inputs states ctx port.bus.width port.bus (env port.bus.width port.name)

/-- Every port in a specified list is correct in the current generated graph. -/
def PortsDenote (inputs states : Array Bool) (env : InputEnv)
    (ctx : Context) (ports : List Port) : Prop :=
  ∀ port ∈ ports, PortDenotes inputs states env ctx port

theorem PortsDenote.nil (inputs states : Array Bool) (env : InputEnv) (ctx : Context) :
    PortsDenote inputs states env ctx [] := by
  intro port h
  simp at h

theorem PortsDenote.of_prefix {inputs states : Array Bool} {env : InputEnv}
    {before after : Context} {ports : List Port}
    (h : PortsDenote inputs states env before ports) (p : ContextPrefix before after) :
    PortsDenote inputs states env after ports := by
  intro port hp
  exact (h port hp).of_prefix p

theorem PortsDenote.append {inputs states : Array Bool} {env : InputEnv}
    {ctx : Context} {left right : List Port}
    (hl : PortsDenote inputs states env ctx left)
    (hr : PortsDenote inputs states env ctx right) :
    PortsDenote inputs states env ctx (left ++ right) := by
  intro port hp
  rcases List.mem_append.mp hp with hp | hp
  · exact hl port hp
  · exact hr port hp

/-- The semantic invariants and append-only relations needed between phases. -/
structure PhaseResult (types : TypeEnv) (inputs states : Array Bool) (env : InputEnv)
    (before after : Context) : Prop where
  inv : DynamicInv inputs states env after
  normal : NormInv types env after
  grows : ContextPrefix before after
  source : SourceFrame before after

theorem PhaseResult.refl {types : TypeEnv} {inputs states : Array Bool} {env : InputEnv}
    {ctx : Context} (inv : DynamicInv inputs states env ctx) (normal : NormInv types env ctx) :
    PhaseResult types inputs states env ctx ctx :=
  ⟨inv,normal,ContextPrefix.refl _,SourceFrame.refl _⟩

theorem PhaseResult.trans {types : TypeEnv} {inputs states : Array Bool} {env : InputEnv}
    {a b c : Context} (ab : PhaseResult types inputs states env a b)
    (bc : PhaseResult types inputs states env b c) :
    PhaseResult types inputs states env a c :=
  ⟨bc.inv,bc.normal,ab.grows.trans bc.grows,ab.source.trans bc.source⟩

/-- Metadata which output publication is not allowed to modify. -/
structure OutputFrame (before after : Context) : Prop where
  name : after.builder.circuit.name = before.builder.circuit.name
  portOrder : after.builder.circuit.portOrder = before.builder.circuit.portOrder
  inputs : after.builder.circuit.inputs = before.builder.circuit.inputs
  flops : after.builder.circuit.flops = before.builder.circuit.flops
  initialValues : after.builder.circuit.initialValues = before.builder.circuit.initialValues

theorem OutputFrame.refl (ctx : Context) : OutputFrame ctx ctx := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem OutputFrame.trans {a b c : Context} (ab : OutputFrame a b) (bc : OutputFrame b c) :
    OutputFrame a c :=
  ⟨bc.name.trans ab.name,bc.portOrder.trans ab.portOrder,bc.inputs.trans ab.inputs,
    bc.flops.trans ab.flops,bc.initialValues.trans ab.initialValues⟩

/-- The concrete context produced by the actual publishOutput action. -/
def outputContext (ctx : Context) (name : String) (bus : Bus) : Context :=
  {ctx with builder := {ctx.builder with circuit := {ctx.builder.circuit with
    outputs := ctx.builder.circuit.outputs.push ⟨name,bus⟩}}}

@[simp] theorem publishOutput_run (name : String) (bus : Bus) (ctx : Context) :
    publishOutput name bus ctx = .ok ((),outputContext ctx name bus) := rfl

theorem publishOutput_success (name : String) (bus : Bus) {before after : Context}
    (run : publishOutput name bus before = .ok ((),after)) :
    after = outputContext before name bus := by
  rw [publishOutput_run] at run
  exact (Prod.mk.inj (Except.ok.inj run)).2.symm

theorem outputContext_prefix (ctx : Context) (name : String) (bus : Bus) :
    ContextPrefix ctx (outputContext ctx name bus) := ⟨Prefix.refl _,WordPrefix.refl _⟩

theorem outputContext_source (ctx : Context) (name : String) (bus : Bus) :
    SourceFrame ctx (outputContext ctx name bus) := ⟨rfl,rfl,rfl,rfl⟩

theorem outputContext_frame (ctx : Context) (name : String) (bus : Bus) :
    OutputFrame ctx (outputContext ctx name bus) := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem outputContext_good {ctx : Context} (name : String) (bus : Bus)
    (h : Good ctx.builder) : Good (outputContext ctx name bus).builder :=
  ⟨h.zero,h.one,h.topological,h.sharing⟩

theorem outputContext_dynamic {inputs states : Array Bool} {env : InputEnv}
    {ctx : Context} (h : DynamicInv inputs states env ctx) (name : String) (bus : Bus) :
    DynamicInv inputs states env (outputContext ctx name bus) :=
  h.extend (outputContext_prefix _ _ _) h.topological
    (outputContext_good name bus h.cache.builder) rfl rfl

theorem outputContext_normal {types : TypeEnv} {env : InputEnv} {ctx : Context}
    (h : NormInv types env ctx) (name : String) (bus : Bus) :
    NormInv types env (outputContext ctx name bus) := ⟨h.types,h.memo⟩

theorem outputContext_result {types : TypeEnv} {inputs states : Array Bool} {env : InputEnv}
    {ctx : Context} (inv : DynamicInv inputs states env ctx) (normal : NormInv types env ctx)
    (name : String) (bus : Bus) :
    PhaseResult types inputs states env ctx (outputContext ctx name bus) :=
  ⟨outputContext_dynamic inv name bus,outputContext_normal normal name bus,
    outputContext_prefix _ _ _,outputContext_source _ _ _⟩

/-- Publishing a proved bus appends exactly one correct named port. -/
theorem publishOutput_correct {types : TypeEnv} {inputs states : Array Bool} {env : InputEnv}
    {before after : Context} (name : String) (bus : Bus)
    (inv : DynamicInv inputs states env before) (normal : NormInv types env before)
    (meaning : BusDenotes inputs states before bus.width bus (env bus.width name))
    (run : publishOutput name bus before = .ok ((),after)) :
    PhaseResult types inputs states env before after ∧ OutputFrame before after ∧
      after.builder.circuit.outputs.toList = before.builder.circuit.outputs.toList ++ [⟨name,bus⟩] ∧
      PortDenotes inputs states env after ⟨name,bus⟩ := by
  rw [publishOutput_success name bus run]
  exact ⟨outputContext_result inv normal _ _,outputContext_frame _ _ _,
    by simp [outputContext],meaning.of_prefix (outputContext_prefix _ _ _)⟩

end LeanEDA.ModulePhaseProofs
