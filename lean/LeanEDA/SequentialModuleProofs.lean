import LeanEDA.SequentialCompileProofs
import LeanEDA.CombinationalModuleProofs

/-! Successful general sequential module synthesis from the real cold entry.
Current input/state and combinational values are independent source data;
clocked RHSs share that old-state environment. The result relates the exact
production circuit, all output ports, source-ordered state bits, reset controls,
and explicit initial annotations. -/
namespace LeanEDA.SequentialModuleProofs
open Backend Synth Elab SourceSizing BackendWordProofs DagProofs
open LoweringCacheProofs LoweringProofs ContextExtensionProofs DynamicLoweringProofs
open ContextualNormalizeProofs InitializationMaps InputInitialization InitialInterfaceProofs
open StateInitialization ModulePhaseProofs ResolverMetadata SequentialSemantics SequentialPhases
open CombinationalModuleProofs

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- A circuit-only evaluation wrapper: semantic predicates observe only the
exact returned circuit, without requiring an internal synthesis state. -/
def circuitContext (design : Design) (circuit : Circuit) : Context :=
  {design,builder := {circuit}}

theorem bitsDenote_circuitContext {inputs states : Array Bool} {env next : InputEnv}
    (design : Design) {ctx : Context} {specs : List StateBitSpec} {flops : List DFF}
    (meaning : BitsDenote inputs states env next ctx specs flops) :
    BitsDenote inputs states env next (circuitContext design ctx.builder.circuit) specs flops := by
  induction meaning with
  | nil => exact List.Forall₂.nil
  | cons head tail ih =>
    exact List.Forall₂.cons ⟨head.qBound,head.dBound,head.clockBound,
      head.qValue,head.dValue,head.clockValue,head.reset⟩ ih

theorem initialsDenote_circuitContext {inputs states : Array Bool} {env : InputEnv}
    (design : Design) {ctx : Context} {specs : List StateBitSpec} {entries : List (Wire × Bool)}
    (meaning : InitialsDenote inputs states env ctx specs entries) :
    InitialsDenote inputs states env (circuitContext design ctx.builder.circuit) specs entries := by
  unfold InitialsDenote at meaning ⊢
  generalize specs.filter (fun spec => spec.initial.isSome) = selected at meaning ⊢
  induction meaning with
  | nil => exact List.Forall₂.nil
  | cons head tail ih =>
    exact List.Forall₂.cons ⟨head.bound,head.current,head.value⟩ ih

/-- Exact public interface, old-state output meaning, next-state DFF meaning,
and source initial annotations of the same checked production circuit. -/
structure CorrectSequentialCircuit (design : Design) (types : TypeEnv)
    (inputs states : Array Bool) (env next : InputEnv) (circuit : Circuit) : Prop where
  name : circuit.name = design.name
  inputShape : portSignature circuit.inputs = inputSignature design.signals.toList
  outputShape : OutputPortsMatch design.signals.toList circuit.outputs.toList
  outputs : ∀ port ∈ circuit.outputs,
    portValue circuit inputs states port = env port.bus.width port.name
  outputBounds : ∀ port ∈ circuit.outputs,
    Bounded circuit.nodes.size port.bus.bits.toList
  bits : BitsDenote inputs states env next (circuitContext design circuit)
    (stateBits types (declarationMap design) design.equations.toList) circuit.flops.toList
  initials : InitialsDenote inputs states env (circuitContext design circuit)
    (stateBits types (declarationMap design) design.equations.toList) circuit.initialValues.toList
  checked : Backend.check circuit = .ok ()

/-- Every D input is read in the common old state, then all DFF values are
returned together in independent source-state order. -/
theorem CorrectSequentialCircuit.next {design : Design} {types : TypeEnv}
    {inputs states : Array Bool} {env next : InputEnv} {circuit : Circuit}
    (correct : CorrectSequentialCircuit design types inputs states env next circuit) :
    circuitNext circuit inputs states =
      sourceNext types (declarationMap design) design.equations.toList env next := by
  apply Array.toList_inj.mp
  simpa [circuitNext,sourceNext,contextValues,circuitContext,arrayValues] using
    correct.bits.nextValues

private theorem matched_observations (circuit : Circuit) (inputs states : Array Bool)
    (env : InputEnv) {declarations : List Signal} {ports : List Port}
    (shape : List.Forall₂ (fun d p => p.name = d.name ∧ p.bus.width = d.width)
      declarations ports)
    (values : ∀ p ∈ ports, portValue circuit inputs states p = env p.bus.width p.name) :
    ports.map (fun p => (p.name,p.bus.width,(portValue circuit inputs states p).toNat)) =
      declarations.map (fun d => (d.name,d.width,(env d.width d.name).toNat)) := by
  induction shape with
  | nil => rfl
  | @cons d p ds ps head tail ih =>
    have value := values p (by simp)
    have rest := ih (fun p hp => values p (List.mem_cons_of_mem _ hp))
    simp only [List.map_cons,rest,value,head.1,head.2]
    rw [show (env p.bus.width d.name).toNat = (env d.width d.name).toNat from
      congrArg (fun width => (env width d.name).toNat) head.2]

theorem CorrectSequentialCircuit.observations {design : Design} {types : TypeEnv}
    {inputs states : Array Bool} {env next : InputEnv} {circuit : Circuit}
    (correct : CorrectSequentialCircuit design types inputs states env next circuit) :
    outputObservations circuit inputs states =
      (design.signals.toList.filter (fun d => d.dir == some .output)).map
        (fun d => (d.name,d.width,(env d.width d.name).toNat)) := by
  apply matched_observations _ _ _ _ correct.outputShape
  intro port hp
  exact correct.outputs port (by simpa using hp)

/-- Success witnesses for every phase actually executed by runDesign. -/
theorem runDesign_success {before after : Context} {circuit : Circuit}
    (run : runDesign before = .ok (circuit,after)) :
    ∃ initialized allocated compiled published clock,
      initializeDesign before = .ok ((),initialized) ∧
      allocateStates before.design.equations.toList initialized = .ok ((),allocated) ∧
      compileStates before.design.equations.toList none allocated = .ok (clock,compiled) ∧
      resolveOutputs before.design.signals.toList compiled = .ok ((),published) ∧
      validateEquations before.design.equations.toList published = .ok ((),after) ∧
      circuit = after.builder.circuit ∧ Backend.check circuit = .ok () := by
  unfold runDesign at run
  obtain ⟨entry,read,getRun,r0⟩ := bind_success (get : S Context) _ run
  change Except.ok (before,before) = Except.ok (entry,read) at getRun
  cases getRun
  obtain ⟨token,initialized,initRun,r1⟩ := bind_success initializeDesign _ r0
  cases token
  obtain ⟨token,allocated,allocateRun,r2⟩ :=
    bind_success (allocateStates before.design.equations.toList) _ r1
  cases token
  obtain ⟨clock,compiled,compileRun,r3⟩ :=
    bind_success (compileStates before.design.equations.toList none) _ r2
  obtain ⟨token,published,outputRun,r4⟩ :=
    bind_success (resolveOutputs before.design.signals.toList) _ r3
  cases token
  obtain ⟨token,validated,equationRun,finishRun⟩ :=
    bind_success (validateEquations before.design.equations.toList) _ r4
  cases token
  obtain ⟨circuitEq,afterEq,checked⟩ := CombinationalPhases.finishCircuit_success finishRun
  subst validated
  exact ⟨initialized,allocated,compiled,published,clock,
    initRun,allocateRun,compileRun,outputRun,equationRun,circuitEq,checked⟩

/-- General successful sequential synthesis: actual input/state allocation,
clocked RHS synthesis, outputs, unused-equation validation, and final checking
compose without assuming the generated circuit already has the desired value. -/
theorem runDesign_correct (design : Design) (options : Synth.Options)
    {types : TypeEnv} {env next : InputEnv}
    (model : DesignSourceModel types env design)
    (clocked : ClockedModel types env next design.equations.toList)
    (inputs states : Array Bool)
    (inputAgree : InputsAgree inputs env design.signals.toList 0)
    (stateAgree : StatesAgree states env
      (stateSignals (declarationMap design) design.equations.toList) 0)
    {after : Context} {circuit : Circuit}
    (run : runDesign (initialContext design options) = .ok (circuit,after)) :
    CorrectSequentialCircuit design types inputs states env next circuit := by
  obtain ⟨initialized,allocated,compiled,published,clock,
    initRun,allocateRun,compileRun,outputRun,equationRun,circuitEq,checked⟩ := runDesign_success run
  have initFrame := initializeDesign_frame initRun
  have allocFrame := allocateStates_frame _ allocateRun
  have inv := allocateStates_after_inputs_dynamicInv design options inputs states env
    inputAgree stateAgree initRun allocateRun
  have initNormal : NormInv types env initialized := by
    rw [initializeDesign_success initRun]
    exact inputContext_normInv design options types env
  have normal := allocateStates_normInv _ initNormal allocateRun
  have initSized := initializeDesign_sized model options initRun
  have stateTypes : ∀ d ∈ stateSignals initialized.declarations design.equations.toList,
      d.width = (types d.name).width := by
    rw [initFrame.source.declarations]
    exact stateSignals_declared_types model
  have sized := allocateStates_sized _ initSized stateTypes allocateRun
  have frame := initFrame.source.trans allocFrame.source
  obtain ⟨statePhase,stateSized,stateFrame,flops,entries,flopList,entryList,flopMeaning,entryMeaning⟩ :=
    compileStates_correct (model.toSizedDesign options) inputs states design.equations.toList
      clocked none inv normal frame sized compileRun
  have signalTypes : ∀ d ∈ design.signals.toList, d.width = (types d.name).width := by
    intro d hd
    exact congrArg WordIR.Ty.width (model.declarations d (by simpa using hd))
  obtain ⟨outputPhase,outputSized,outputFrame,produced,outputList,outputShape,outputMeaning⟩ :=
    resolveOutputs_correct (model.toSizedDesign options) inputs states design.signals.toList
      signalTypes statePhase.inv statePhase.normal (frame.trans statePhase.source) stateSized outputRun
  obtain ⟨equationPhase,_,metadata,_⟩ :=
    validateEquations_correct (model.toSizedDesign options) inputs states design.equations.toList
      outputPhase.inv outputPhase.normal ((frame.trans statePhase.source).trans outputPhase.source)
      outputSized equationRun
  have allocatedMetadata := allocateStates_metadata _ allocateRun
  have interface := inputContext_interface design options
  have initEq : initialized = inputContext design options := initializeDesign_success initRun
  rw [← initEq] at interface
  have finalOutputs : after.builder.circuit.outputs.toList = produced := by
    rw [metadata.outputs,outputList,stateFrame.outputs,allocatedMetadata.outputs,interface.2.2.1]
    rfl
  have finalFlops : after.builder.circuit.flops.toList = flops := by
    rw [metadata.flops,outputFrame.flops,flopList,allocatedMetadata.flops,interface.2.2.2.1]
    rfl
  have finalEntries : after.builder.circuit.initialValues.toList = entries := by
    rw [metadata.initialValues,outputFrame.initialValues,entryList,
      allocatedMetadata.initialValues,interface.2.2.2.2.1]
    rfl
  have finalOutputsMeaning := outputMeaning.of_prefix equationPhase.grows
  have tailPrefix := outputPhase.grows.trans equationPhase.grows
  have finalBits := flopMeaning.of_prefix tailPrefix
  have finalInitials := entryMeaning.of_prefix tailPrefix
  subst circuit
  constructor
  · exact metadata.name.trans (outputFrame.name.trans
      (stateFrame.name.trans (allocatedMetadata.name.trans interface.1)))
  · rw [metadata.inputs,outputFrame.inputs,stateFrame.inputs,allocatedMetadata.inputs]
    exact interface.2.2.2.2.2
  · rw [finalOutputs]
    exact outputShape
  · intro port hp
    have member : port ∈ produced := by
      rw [← finalOutputs]
      simpa using hp
    exact (finalOutputsMeaning port member).correct
  · intro port hp
    have member : port ∈ produced := by
      rw [← finalOutputs]
      simpa using hp
    exact (finalOutputsMeaning port member).bounds
  · rw [finalFlops]
    exact bitsDenote_circuitContext design finalBits
  · rw [finalEntries]
    exact initialsDenote_circuitContext design finalInitials
  · exact checked

/-- The actual detailed public entry returns the exact sequential circuit
proved above; Word-root reporting does not replace its circuit. -/
theorem synthesizeDetailed_correct (design : Design) (options : Synth.Options)
    {types : TypeEnv} {env next : InputEnv}
    (model : DesignSourceModel types env design)
    (clocked : ClockedModel types env next design.equations.toList)
    (inputs states : Array Bool)
    (inputAgree : InputsAgree inputs env design.signals.toList 0)
    (stateAgree : StatesAgree states env
      (stateSignals (declarationMap design) design.equations.toList) 0)
    {result : Result} (run : synthesizeDetailed design options = .ok result) :
    CorrectSequentialCircuit design types inputs states env next result.circuit := by
  obtain ⟨_,moduleRun⟩ := CombinationalPhases.synthesizeDetailed_runDesign design options run
  exact runDesign_correct design options model clocked inputs states inputAgree stateAgree moduleRun

theorem synthesize_correct (design : Design) (options : Synth.Options)
    {types : TypeEnv} {env next : InputEnv}
    (model : DesignSourceModel types env design)
    (clocked : ClockedModel types env next design.equations.toList)
    (inputs states : Array Bool)
    (inputAgree : InputsAgree inputs env design.signals.toList 0)
    (stateAgree : StatesAgree states env
      (stateSignals (declarationMap design) design.equations.toList) 0)
    {circuit : Circuit} (run : synthesize design options = .ok circuit) :
    CorrectSequentialCircuit design types inputs states env next circuit := by
  obtain ⟨_,moduleRun⟩ := CombinationalPhases.synthesize_runDesign design options run
  exact runDesign_correct design options model clocked inputs states inputAgree stateAgree moduleRun

end LeanEDA.SequentialModuleProofs
