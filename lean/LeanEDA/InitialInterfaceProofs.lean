import LeanEDA.InputInitializationSemantics
import LeanEDA.ResolverMetadata

/-! The cold initializer establishes declared binding widths and the complete
input interface shape, in addition to its existing positional value theorem. -/
namespace LeanEDA.InitialInterfaceProofs
open Backend Synth Elab SourceSizing InputInitialization InitializationMaps
open ResolverMetadata LoweringCacheProofs

def inputSignature (signals : List Signal) : List (String × Nat) :=
  (signals.filter (fun d => d.dir == some .input)).map (fun d => (d.name,d.width))

def portSignature (ports : Array Port) : List (String × Nat) :=
  ports.toList.map (fun p => (p.name,p.bus.width))

theorem layoutInputs_sized (types : TypeEnv) (signals : List Signal)
    (signalTypes : ∀ d ∈ signals, d.width = (types d.name).width)
    (ctx : Context) (sized : BindingsSized types ctx) :
    BindingsSized types (layoutInputs signals ctx) := by
  induction signals generalizing ctx with
  | nil => exact sized
  | cons d rest ih =>
    have tailTypes : ∀ signal ∈ rest, signal.width = (types signal.name).width :=
      fun signal hs => signalTypes signal (List.mem_cons_of_mem _ hs)
    by_cases hd : d.dir == some .input
    · simp only [layoutInputs,hd,if_true]
      apply ih tailTypes
      intro name bus lookup
      change (ctx.values.insert d.name
        (Bus.ofArray (wireRange ctx.builder.circuit.nodes.size d.width)))[name]? = some bus at lookup
      by_cases same : d.name = name
      · subst name
        simp only [Std.HashMap.getElem?_insert_self] at lookup
        cases lookup
        simpa [Bus.ofArray] using signalTypes d (by simp)
      · have old : ctx.values[name]? = some bus := by
          simpa only [Std.HashMap.getElem?_insert,beq_iff_eq,same,if_false] using lookup
        exact sized name bus old
    · simpa only [layoutInputs,hd,if_false] using ih tailTypes ctx sized

theorem inputContext_sized {types : TypeEnv} {env : InputEnv} {design : Design}
    (model : DesignSourceModel types env design) (options : Synth.Options) :
    BindingsSized types (inputContext design options) := by
  apply layoutInputs_sized
  · intro d hd
    exact congrArg WordIR.Ty.width (model.declarations d (by simpa using hd))
  · exact BindingsSized.empty types _ rfl

theorem initializeDesign_sized {types : TypeEnv} {env : InputEnv} {design : Design}
    (model : DesignSourceModel types env design) (options : Synth.Options)
    {initialized : Context}
    (run : initializeDesign (initialContext design options) = .ok ((),initialized)) :
    BindingsSized types initialized := by
  rw [initializeDesign_success run]
  exact inputContext_sized model options

/-- Input allocation changes no output, flop or initial-value metadata. -/
theorem layoutInputs_interface (signals : List Signal) (ctx : Context) :
    (layoutInputs signals ctx).builder.circuit.name = ctx.builder.circuit.name ∧
    (layoutInputs signals ctx).builder.circuit.portOrder = ctx.builder.circuit.portOrder ∧
    (layoutInputs signals ctx).builder.circuit.outputs = ctx.builder.circuit.outputs ∧
    (layoutInputs signals ctx).builder.circuit.flops = ctx.builder.circuit.flops ∧
    (layoutInputs signals ctx).builder.circuit.initialValues = ctx.builder.circuit.initialValues ∧
    portSignature (layoutInputs signals ctx).builder.circuit.inputs =
      portSignature ctx.builder.circuit.inputs ++ inputSignature signals := by
  induction signals generalizing ctx with
  | nil => simp [layoutInputs,inputSignature]
  | cons d rest ih =>
    by_cases hd : d.dir == some .input
    · simp only [layoutInputs,hd,if_true]
      have result := ih (publishInput (addInputNodes ctx d.name 0 d.width) d.name
        (wireRange ctx.builder.circuit.nodes.size d.width))
      simpa [publishInput,addInputNodes,portSignature,inputSignature,
        List.filter_cons,hd,Bus.ofArray,List.append_assoc] using result
    · simpa only [layoutInputs,inputSignature,List.filter_cons,hd,if_false] using ih ctx

theorem inputContext_interface (design : Design) (options : Synth.Options) :
    (inputContext design options).builder.circuit.name = design.name ∧
    (inputContext design options).builder.circuit.portOrder = #[] ∧
    (inputContext design options).builder.circuit.outputs = #[] ∧
    (inputContext design options).builder.circuit.flops = #[] ∧
    (inputContext design options).builder.circuit.initialValues = #[] ∧
    portSignature (inputContext design options).builder.circuit.inputs =
      inputSignature design.signals.toList := by
  simpa only [inputContext,namedContext,initialContext,portSignature,Array.toList_empty,
    List.map_nil,List.nil_append] using
      layoutInputs_interface design.signals.toList (namedContext (initialContext design options))

end LeanEDA.InitialInterfaceProofs
