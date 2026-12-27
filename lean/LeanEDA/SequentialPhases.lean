import LeanEDA.ModulePhaseProofs
import LeanEDA.SequentialSemantics

/-! Contracts for the actual sequential compilation phase. The independent
environment describes current inputs/state and combinational equations; `next`
describes clocked RHSs evaluated in that same old environment. -/
namespace LeanEDA.SequentialPhases
open Backend Synth Elab SourceSizing DagProofs
open BackendWordProofs LoweringCacheProofs ContextExtensionProofs
open DynamicLoweringProofs ContextualNormalizeProofs ContextualResolverProofs
open ModulePhaseProofs ResolverMetadata SequentialSemantics
open LoweringProofs ResolverProofs BackendBusProofs BusStructuralProofs BusConditionProofs

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def ResetDenotes (inputs states : Array Bool) (env : InputEnv) (ctx : Context)
    (spec : StateBitSpec) (actual : Option (Wire × Bool × Bool)) : Prop :=
  match spec.reset,actual with
  | none,none => True
  | some (name,high,value),some (wire,polarity,bitValue) =>
      wire < ctx.builder.circuit.nodes.size ∧ polarity = high ∧
      bitValue = (BitVec.ofNat spec.width value).getLsbD spec.bit ∧
      contextValues inputs states ctx wire = (env 1 name).getLsbD 0
  | _,_ => False

structure BitDenotes (inputs states : Array Bool) (env next : InputEnv)
    (ctx : Context) (spec : StateBitSpec) (flop : DFF) : Prop where
  qBound : flop.q < ctx.builder.circuit.nodes.size
  dBound : flop.d < ctx.builder.circuit.nodes.size
  clockBound : flop.clock < ctx.builder.circuit.nodes.size
  qValue : contextValues inputs states ctx flop.q = (env spec.width spec.name).getLsbD spec.bit
  dValue : contextValues inputs states ctx flop.d = (next spec.width spec.name).getLsbD spec.bit
  clockValue : contextValues inputs states ctx flop.clock = (env 1 spec.clock).getLsbD 0
  reset : ResetDenotes inputs states env ctx spec flop.asyncReset

def BitsDenote (inputs states : Array Bool) (env next : InputEnv)
    (ctx : Context) (specs : List StateBitSpec) (flops : List DFF) : Prop :=
  List.Forall₂ (BitDenotes inputs states env next ctx) specs flops

def bitSpecs (name : String) (width : Nat) (clock : String)
    (reset : Option (String × Bool × Nat)) (initial : Option Nat)
    (first count : Nat) : List StateBitSpec :=
  (List.range' first count).map fun bit => ⟨name,width,bit,clock,reset,initial⟩

/-- An initial annotation is a constraint on a current-state leaf, not a
silent assumption that an unspecified register starts at zero. -/
structure InitialDenotes (inputs states : Array Bool) (env : InputEnv)
    (ctx : Context) (spec : StateBitSpec) (entry : Wire × Bool) : Prop where
  bound : entry.1 < ctx.builder.circuit.nodes.size
  current : contextValues inputs states ctx entry.1 = (env spec.width spec.name).getLsbD spec.bit
  value : ∃ value, spec.initial = some value ∧
    entry.2 = (BitVec.ofNat spec.width value).getLsbD spec.bit

def InitialsDenote (inputs states : Array Bool) (env : InputEnv)
    (ctx : Context) (specs : List StateBitSpec) (entries : List (Wire × Bool)) : Prop :=
  List.Forall₂ (InitialDenotes inputs states env ctx)
    (specs.filter (fun spec => spec.initial.isSome)) entries

theorem InitialDenotes.of_prefix {inputs states : Array Bool} {env : InputEnv}
    {before after : Context} {spec : StateBitSpec} {entry : Wire × Bool}
    (h : InitialDenotes inputs states env before spec entry) (p : ContextPrefix before after) :
    InitialDenotes inputs states env after spec entry :=
  ⟨Nat.lt_of_lt_of_le h.bound p.graph.size_le,
    (contextValues_prefix p inputs states entry.1 h.bound).trans h.current,h.value⟩

theorem InitialsDenote.of_prefix {inputs states : Array Bool} {env : InputEnv}
    {before after : Context} {specs : List StateBitSpec} {entries : List (Wire × Bool)}
    (h : InitialsDenote inputs states env before specs entries) (p : ContextPrefix before after) :
    InitialsDenote inputs states env after specs entries := by
  unfold InitialsDenote at h ⊢
  generalize specs.filter (fun spec => spec.initial.isSome) = selected at h ⊢
  induction h with
  | nil => exact List.Forall₂.nil
  | cons head tail ih => exact List.Forall₂.cons (head.of_prefix p) ih

theorem BitsDenote.append {inputs states : Array Bool} {env next : InputEnv}
    {ctx : Context} {sa sb : List StateBitSpec} {fa fb : List DFF}
    (a : BitsDenote inputs states env next ctx sa fa)
    (b : BitsDenote inputs states env next ctx sb fb) :
    BitsDenote inputs states env next ctx (sa++sb) (fa++fb) := by
  induction a with
  | nil => exact b
  | cons head tail ih => exact List.Forall₂.cons head ih

theorem InitialsDenote.append {inputs states : Array Bool} {env : InputEnv}
    {ctx : Context} {sa sb : List StateBitSpec} {ea eb : List (Wire × Bool)}
    (a : InitialsDenote inputs states env ctx sa ea)
    (b : InitialsDenote inputs states env ctx sb eb) :
    InitialsDenote inputs states env ctx (sa++sb) (ea++eb) := by
  unfold InitialsDenote at a b ⊢
  rw [List.filter_append]
  generalize sa.filter (fun spec => spec.initial.isSome) = selected at a ⊢
  induction a with
  | nil => exact b
  | cons head tail ih => exact List.Forall₂.cons head ih

/-- State publication leaves ordinary interface fields intact. -/
structure StateFrame (before after : Context) : Prop where
  name : after.builder.circuit.name = before.builder.circuit.name
  portOrder : after.builder.circuit.portOrder = before.builder.circuit.portOrder
  inputs : after.builder.circuit.inputs = before.builder.circuit.inputs
  outputs : after.builder.circuit.outputs = before.builder.circuit.outputs

theorem StateFrame.refl (ctx : Context) : StateFrame ctx ctx := ⟨rfl,rfl,rfl,rfl⟩

theorem StateFrame.trans {a b c : Context} (ab : StateFrame a b)
    (bc : StateFrame b c) : StateFrame a c :=
  ⟨bc.name.trans ab.name,bc.portOrder.trans ab.portOrder,
    bc.inputs.trans ab.inputs,bc.outputs.trans ab.outputs⟩

theorem StateFrame.of_metadata {a b : Context}
    (h : CircuitMetadata a.builder.circuit b.builder.circuit) : StateFrame a b :=
  ⟨h.name,h.portOrder,h.inputs,h.outputs⟩

theorem ResetDenotes.of_prefix {inputs states : Array Bool} {env : InputEnv}
    {before after : Context} {spec : StateBitSpec} {actual : Option (Wire × Bool × Bool)}
    (h : ResetDenotes inputs states env before spec actual) (p : ContextPrefix before after) :
    ResetDenotes inputs states env after spec actual := by
  cases hr : spec.reset with
  | none => cases actual <;> simp_all [ResetDenotes]
  | some reset =>
    rcases reset with ⟨name,high,value⟩
    cases actual with
    | none => simp [ResetDenotes,hr] at h
    | some actual =>
      rcases actual with ⟨wire,polarity,bitValue⟩
      simp only [ResetDenotes,hr] at h ⊢
      refine ⟨Nat.lt_of_lt_of_le h.1 p.graph.size_le,h.2.1,h.2.2.1,?_⟩
      exact (contextValues_prefix p inputs states wire h.1).trans h.2.2.2

theorem BitDenotes.of_prefix {inputs states : Array Bool} {env next : InputEnv}
    {before after : Context} {spec : StateBitSpec} {flop : DFF}
    (h : BitDenotes inputs states env next before spec flop) (p : ContextPrefix before after) :
    BitDenotes inputs states env next after spec flop :=
  ⟨Nat.lt_of_lt_of_le h.qBound p.graph.size_le,
   Nat.lt_of_lt_of_le h.dBound p.graph.size_le,
   Nat.lt_of_lt_of_le h.clockBound p.graph.size_le,
   (contextValues_prefix p inputs states _ h.qBound).trans h.qValue,
   (contextValues_prefix p inputs states _ h.dBound).trans h.dValue,
   (contextValues_prefix p inputs states _ h.clockBound).trans h.clockValue,
   h.reset.of_prefix p⟩

theorem BitsDenote.of_prefix {inputs states : Array Bool} {env next : InputEnv}
    {before after : Context} {specs : List StateBitSpec} {flops : List DFF}
    (h : BitsDenote inputs states env next before specs flops) (p : ContextPrefix before after) :
    BitsDenote inputs states env next after specs flops := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons head tail ih => exact List.Forall₂.cons (head.of_prefix p) ih

theorem BitDenotes.nextValue {inputs states : Array Bool} {env next : InputEnv}
    {ctx : Context} {spec : StateBitSpec} {flop : DFF}
    (h : BitDenotes inputs states env next ctx spec flop) :
    flopNext (contextValues inputs states ctx) flop = spec.nextValue env next := by
  have hr := h.reset
  cases hs : spec.reset with
  | none =>
    cases hf : flop.asyncReset with
    | none => simpa [flopNext,StateBitSpec.nextValue,hs,hf] using h.dValue
    | some value => simp [ResetDenotes,hs,hf] at hr
  | some reset =>
    rcases reset with ⟨name,high,value⟩
    cases hf : flop.asyncReset with
    | none => simp [ResetDenotes,hs,hf] at hr
    | some actual =>
      rcases actual with ⟨wire,polarity,bitValue⟩
      simp only [ResetDenotes,hs,hf] at hr
      simp only [flopNext,StateBitSpec.nextValue,hs,hf,hr.2.1,hr.2.2.1,hr.2.2.2,h.dValue]

theorem BitsDenote.nextValues {inputs states : Array Bool} {env next : InputEnv}
    {ctx : Context} {specs : List StateBitSpec} {flops : List DFF}
    (h : BitsDenote inputs states env next ctx specs flops) :
    flops.map (flopNext (contextValues inputs states ctx)) =
      specs.map (fun spec => spec.nextValue env next) := by
  induction h with
  | nil => rfl
  | cons head tail ih => simp only [List.map_cons,head.nextValue,ih]

/-- Changing only sequential annotations cannot change the current gate values. -/
def stateMetadataContext (ctx : Context) (flops : Array DFF)
    (initialValues : Array (Wire × Bool)) : Context :=
  {ctx with builder := {ctx.builder with circuit := {ctx.builder.circuit with
    flops,initialValues}}}

def flopContext (ctx : Context) (flop : DFF) : Context :=
  stateMetadataContext ctx (ctx.builder.circuit.flops.push flop) ctx.builder.circuit.initialValues

def initialValueContext (ctx : Context) (entry : Wire × Bool) : Context :=
  stateMetadataContext ctx ctx.builder.circuit.flops (ctx.builder.circuit.initialValues.push entry)

theorem stateMetadataContext_prefix (ctx : Context) (flops : Array DFF)
    (initialValues : Array (Wire × Bool)) :
    ContextPrefix ctx (stateMetadataContext ctx flops initialValues) :=
  ⟨Prefix.refl _,WordPrefix.refl _⟩

theorem stateMetadataContext_phase {types : TypeEnv} {inputs states : Array Bool}
    {env : InputEnv} {ctx : Context} (inv : DynamicInv inputs states env ctx)
    (normal : NormInv types env ctx) (flops : Array DFF)
    (initialValues : Array (Wire × Bool)) :
    PhaseResult types inputs states env ctx (stateMetadataContext ctx flops initialValues) := by
  refine ⟨inv.extend (stateMetadataContext_prefix _ _ _) inv.topological ?_ rfl rfl,
    ⟨normal.types,normal.memo⟩,stateMetadataContext_prefix _ _ _,⟨rfl,rfl,rfl,rfl⟩⟩
  exact ⟨inv.cache.builder.zero,inv.cache.builder.one,
    inv.cache.builder.topological,inv.cache.builder.sharing⟩

theorem bus_bit_bound {inputs states : Array Bool} {ctx : Context}
    {width : Nat} {bus : Bus} {value : BitVec width}
    (meaning : BusDenotes inputs states ctx width bus value) (bit : Nat) (bound : bit < width) :
    bus.bits[bit]! < ctx.builder.circuit.nodes.size := by
  have hb : bit < bus.bits.size := by simpa [Bus.bits,meaning.width_eq] using bound
  rw [getElem!_pos bus.bits bit hb]
  apply meaning.bounds
  exact List.getElem_mem (by simpa using hb)

theorem bus_bit_value {inputs states : Array Bool} {ctx : Context}
    {width : Nat} {bus : Bus} {value : BitVec width}
    (meaning : BusDenotes inputs states ctx width bus value) (bit : Nat) (bound : bit < width) :
    contextValues inputs states ctx bus.bits[bit]! = value.getLsbD bit := by
  rw [← busWord_bit width bus (contextValues inputs states ctx) meaning.width_eq bit bound,
    meaning.correct]

/-- Actual contextual normalization followed by actual lazy lowering, including
assignment-width truncation, against the unchanged incoming state environment. -/
theorem normalize_lower_correct {types : TypeEnv} {env : InputEnv} {world : Context}
    (model : SizedDesign types env world) (inputs states : Array Bool)
    (expr : SourceExpr) (width : Nat) {before normalized after : Context}
    {word : WordIR.Word} {bus : Bus}
    (inv : DynamicInv inputs states env before) (normal : NormInv types env before)
    (frame : SourceFrame world before) (sized : BindingsSized types before)
    (hn : (normalize expr.rtl width) before = .ok (word,normalized))
    (hl : lowerWord word.expr normalized = .ok (bus,after)) :
    PhaseResult types inputs states env before after ∧ BindingsSized types after ∧
      CircuitMetadata before.builder.circuit after.builder.circuit ∧
      BusDenotes inputs states after width (resize bus width) (expr.assign types env width) := by
  have n := normalizeWith_source types defaultNormalizeFuel env expr width none
    (by rw [frame.declarations]; exact model.declarations) normal inv.topological hn
  have ni := inv.extend n.frame.prefix n.topological
    (by rw [n.frame.builder]; exact inv.cache.builder) n.frame.lowered n.frame.values
  have nf := frame.trans n.frame.source
  have ns := sized.of_values n.frame.values
  have l := lowerWord_resolving (NormInv types env) (normInv_resolverClosed types env)
    inputs states env world (contextual_normalizer_correct model inputs states)
    word.expr ni n.inv nf n.meaning.scope hl
  have meta := lowerWordWith_metadata_sized types inputs states env world resolve
    (resolve_contextual_correct model inputs states)
    (fun name _ _ _ hi hnorm hframe hsized hr =>
      resolve_metadata_sized model inputs states name hi hnorm hframe hsized hr)
    defaultLowerFuel word.expr ni n.inv nf n.meaning.scope ns hl
  refine ⟨⟨l.inv,l.admissible,n.frame.prefix.trans l.grows,n.frame.source.trans l.source⟩,
    meta.2,?_,?_⟩
  · have nm : CircuitMetadata before.builder.circuit normalized.builder.circuit := by
      rw [n.frame.builder]
      exact CircuitMetadata.refl _
    exact nm.trans meta.1
  · refine ⟨resize_width _ _,resize_bounded _ _ l.denotes.bounds
      (Nat.lt_of_lt_of_le (by decide : 0 < 2) l.inv.cache.builder.size_ge_two),?_⟩
    rw [resize_unsigned_value _ _ _ l.inv.cache.zero,l.denotes.width_eq,l.denotes.correct]
    simpa only [Int.ofNat_eq_coe,BitVec.ofInt_natCast] using n.meaning.assigned width

end LeanEDA.SequentialPhases
