import LeanEDA.CombinationalPhases
import LeanEDA.InitialInterfaceProofs
import LeanEDA.ModulePhaseProofs

/-! Complete successful combinational module synthesis from the real cold
entry. The original-array source model and positional input agreement remain
explicit. No generated output is used to define the independent source value.
Parsing, general source-environment construction, sequential composition and
Verilog serialization are separate proof obligations. -/
namespace LeanEDA.CombinationalModuleProofs
open Backend Synth Elab SourceSizing BackendWordProofs DagProofs
open LoweringCacheProofs ContextExtensionProofs ContextualNormalizeProofs
open InitializationMaps InputInitialization InitialInterfaceProofs
open CombinationalPhases ModulePhaseProofs

/-- Read a published port from the returned Circuit, without an internal
synthesis Context. Bit order is the standard least-significant-bit bus order. -/
def portValue (circuit : Circuit) (inputs states : Array Bool) (port : Port) :
    BitVec port.bus.width :=
  busWord port.bus.width port.bus (arrayValues (Backend.evaluate circuit inputs states))

/-- The exact public circuit interface and every output's source meaning.
The checker success is recorded on the same returned Circuit. -/
structure CorrectCircuit (design : Design) (inputs states : Array Bool)
    (env : InputEnv) (circuit : Circuit) : Prop where
  name : circuit.name = design.name
  inputShape : portSignature circuit.inputs = inputSignature design.signals.toList
  outputShape : OutputPortsMatch design.signals.toList circuit.outputs.toList
  outputs : ∀ port ∈ circuit.outputs,
    portValue circuit inputs states port = env port.bus.width port.name
  outputBounds : ∀ port ∈ circuit.outputs,
    Bounded circuit.nodes.size port.bus.bits.toList
  flops : circuit.flops = #[]
  initialValues : circuit.initialValues = #[]
  checked : Backend.check circuit = .ok ()

/-- User-visible output observations retain names, widths and unsigned values. -/
def outputObservations (circuit : Circuit) (inputs states : Array Bool) :
    List (String × Nat × Nat) :=
  circuit.outputs.toList.map (fun port =>
    (port.name,port.bus.width,(portValue circuit inputs states port).toNat))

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

theorem CorrectCircuit.observations {design : Design} {inputs states : Array Bool}
    {env : InputEnv} {circuit : Circuit} (correct : CorrectCircuit design inputs states env circuit) :
    outputObservations circuit inputs states =
      (design.signals.toList.filter (fun d => d.dir == some .output)).map
        (fun d => (d.name,d.width,(env d.width d.name).toNat)) := by
  apply matched_observations _ _ _ _ correct.outputShape
  intro port hp
  exact correct.outputs port (by simpa using hp)

/-- The actual full combinational runDesign, including all output publication,
otherwise-unused equation validation, structural checking and final extraction,
returns the declared interface with every output equal to its source value. -/
theorem runDesign_correct (design : Design) (options : Synth.Options)
    {types : TypeEnv} {env : InputEnv}
    (combinational : Combinational design)
    (model : DesignSourceModel types env design) (inputs states : Array Bool)
    (agree : InputsAgree inputs env design.signals.toList 0)
    {after : Context} {circuit : Circuit}
    (run : runDesign (initialContext design options) = .ok (circuit,after)) :
    CorrectCircuit design inputs states env circuit := by
  obtain ⟨initialized,published,initRun,outputRun,equationRun,circuitEq,checked⟩ :=
    runDesign_combinational_success combinational run
  have initFrame := initializeDesign_frame initRun
  have inv := initializeDesign_dynamicInv design options inputs states env agree initRun
  have normal : NormInv types env initialized := by
    rw [initializeDesign_success initRun]
    exact inputContext_normInv design options types env
  have sized := initializeDesign_sized model options initRun
  have signalTypes : ∀ d ∈ design.signals.toList, d.width = (types d.name).width := by
    intro d hd
    exact congrArg WordIR.Ty.width (model.declarations d (by simpa using hd))
  obtain ⟨outputPhase,outputSized,outputFrame,produced,outputList,outputShape,outputMeaning⟩ :=
    resolveOutputs_correct (model.toSizedDesign options) inputs states design.signals.toList
      signalTypes inv normal initFrame.source sized outputRun
  obtain ⟨equationPhase,_,metadata,_⟩ :=
    validateEquations_correct (model.toSizedDesign options) inputs states design.equations.toList
      outputPhase.inv outputPhase.normal (initFrame.source.trans outputPhase.source)
      outputSized equationRun
  have interface := inputContext_interface design options
  have initEq : initialized = inputContext design options := initializeDesign_success initRun
  rw [← initEq] at interface
  have finalOutputs : after.builder.circuit.outputs.toList = produced := by
    rw [metadata.outputs,outputList,interface.2.2.1]
    rfl
  have finalMeaning := outputMeaning.of_prefix equationPhase.grows
  subst circuit
  constructor
  · exact metadata.name.trans (outputFrame.name.trans interface.1)
  · rw [metadata.inputs,outputFrame.inputs]
    exact interface.2.2.2.2.2
  · rw [finalOutputs]
    exact outputShape
  · intro port hp
    have member : port ∈ produced := by
      rw [← finalOutputs]
      simpa using hp
    exact (finalMeaning port member).correct
  · intro port hp
    have member : port ∈ produced := by
      rw [← finalOutputs]
      simpa using hp
    exact (finalMeaning port member).bounds
  · exact metadata.flops.trans (outputFrame.flops.trans interface.2.2.2.1)
  · exact metadata.initialValues.trans
      (outputFrame.initialValues.trans interface.2.2.2.2.1)
  · exact checked

/-- The public detailed synthesis entry returns that exact proved circuit;
its later Word-root reporting does not substitute another circuit. -/
theorem synthesizeDetailed_correct (design : Design) (options : Synth.Options)
    {types : TypeEnv} {env : InputEnv}
    (combinational : Combinational design)
    (model : DesignSourceModel types env design) (inputs states : Array Bool)
    (agree : InputsAgree inputs env design.signals.toList 0)
    {result : Result} (run : synthesizeDetailed design options = .ok result) :
    CorrectCircuit design inputs states env result.circuit := by
  obtain ⟨_,moduleRun⟩ := synthesizeDetailed_runDesign design options run
  exact runDesign_correct design options combinational model inputs states agree moduleRun

/-- Public circuit-only synthesis has the same combinational contract. -/
theorem synthesize_correct (design : Design) (options : Synth.Options)
    {types : TypeEnv} {env : InputEnv}
    (combinational : Combinational design)
    (model : DesignSourceModel types env design) (inputs states : Array Bool)
    (agree : InputsAgree inputs env design.signals.toList 0)
    {circuit : Circuit} (run : synthesize design options = .ok circuit) :
    CorrectCircuit design inputs states env circuit := by
  obtain ⟨_,moduleRun⟩ := synthesize_runDesign design options run
  exact runDesign_correct design options combinational model inputs states agree moduleRun

end LeanEDA.CombinationalModuleProofs
