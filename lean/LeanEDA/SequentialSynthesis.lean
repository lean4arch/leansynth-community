import LeanEDA.SequentialSourceProofs
import LeanEDA.SequentialModuleProofs
import LeanEDA.SequentialEvents
import LeanEDA.SequentialSourceInitial

/-! Executable source planning followed by the production sequential synthesizer.
One successful run gives general old-state output, simultaneous next-state,
abstract-event and finite-trace correctness. No user-written environment or
equation interpretation is required. -/
namespace LeanEDA.SequentialSynthesis
open Backend Elab SequentialSource SequentialSemantics SequentialEvents
open SequentialModuleProofs CombinationalModuleProofs

structure Result (design : Design) where
  plan : Plan design
  synthesis : Synth.Result

def compile (design : Design) (options : Synth.Options := {}) :
    Except String (Result design) :=
  match SequentialSource.prepare design with
  | .error message => .error message
  | .ok plan =>
    match Synth.synthesizeDetailed design options with
    | .error message => .error message
    | .ok synthesis => .ok ⟨plan,synthesis⟩

def _root_.LeanEDA.SequentialSource.Plan.event {design : Design} (plan : Plan design) (inputs states : Array Bool)
    (positiveEdge : Bool) : Array Bool :=
  sourceEvent plan.types (Synth.declarationMap design) design.equations.toList
    (plan.env inputs states) (plan.next inputs states) positiveEdge

def _root_.LeanEDA.SequentialSource.Plan.eventTrace {design : Design} (plan : Plan design) (initial : Array Bool)
    (inputs : Nat → Array Bool) (positiveEdges : Nat → Bool) : Nat → Array Bool
  | 0 => initial
  | time+1 => plan.event (inputs time) (plan.eventTrace initial inputs positiveEdges time)
      (positiveEdges time)

def circuitTrace (circuit : Circuit) (initial : Array Bool)
    (inputs : Nat → Array Bool) : Nat → Array Bool
  | 0 => initial
  | time+1 => circuitNext circuit (inputs time) (circuitTrace circuit initial inputs time)

def circuitEventTrace (circuit : Circuit) (initial : Array Bool)
    (inputs : Nat → Array Bool) (positiveEdges : Nat → Bool) : Nat → Array Bool
  | 0 => initial
  | time+1 => circuitEvent circuit (inputs time)
      (circuitEventTrace circuit initial inputs positiveEdges time) (positiveEdges time)

theorem compile_plan {design : Design} {options : Synth.Options}
    {result : Result design} (run : compile design options = .ok result) :
    SequentialSource.prepare design = .ok result.plan := by
  unfold compile at run
  split at run
  · cases run
  · next plan planRun =>
    split at run
    · cases run
    · cases run
      exact planRun

theorem compile_synthesis {design : Design} {options : Synth.Options}
    {result : Result design} (run : compile design options = .ok result) :
    Synth.synthesizeDetailed design options = .ok result.synthesis := by
  unfold compile at run
  split at run
  · cases run
  · split at run
    · cases run
    · next synthesis synthesisRun =>
      cases run
      exact synthesisRun

/-- Inputs and arbitrary old state are automatically interpreted by the source
plan, while the circuit is exactly the actual successful synthesis result. -/
theorem compile_correct {design : Design} {options : Synth.Options}
    {result : Result design} (run : compile design options = .ok result)
    (inputs states : Array Bool) :
    CorrectSequentialCircuit design result.plan.types inputs states
      (result.plan.env inputs states) (result.plan.next inputs states) result.synthesis.circuit := by
  exact SequentialModuleProofs.synthesizeDetailed_correct design options
    (SequentialSource.sourceModel result.plan inputs states)
    (SequentialSource.clockedModel result.plan inputs states) inputs states
    (SequentialSource.inputsAgree result.plan inputs states)
    (SequentialSource.statesAgree result.plan inputs states) (compile_synthesis run)

theorem compile_observations {design : Design} {options : Synth.Options}
    {result : Result design} (run : compile design options = .ok result)
    (inputs states : Array Bool) :
    outputObservations result.synthesis.circuit inputs states = result.plan.outputs inputs states :=
  (compile_correct run inputs states).observations

theorem compile_next {design : Design} {options : Synth.Options}
    {result : Result design} (run : compile design options = .ok result)
    (inputs states : Array Bool) :
    circuitNext result.synthesis.circuit inputs states = result.plan.step inputs states :=
  (compile_correct run inputs states).next

/-- Active asynchronous reset wins on both kinds of supplied event; otherwise
the event either updates every DFF together or holds every old state bit. -/
theorem compile_event {design : Design} {options : Synth.Options}
    {result : Result design} (run : compile design options = .ok result)
    (inputs states : Array Bool) (positiveEdge : Bool) :
    circuitEvent result.synthesis.circuit inputs states positiveEdge =
      result.plan.event inputs states positiveEdge := by
  apply Array.toList_inj.mp
  simpa [circuitEvent,Plan.event,sourceEvent,LoweringCacheProofs.contextValues,
    circuitContext,DagProofs.arrayValues] using
    (compile_correct run inputs states).bits.eventValues positiveEdge

/-- The same initial state and every finite input prefix give exactly the same
state sequence. This is induction over an arbitrary time, not bounded checking. -/
theorem compile_trace {design : Design} {options : Synth.Options}
    {result : Result design} (run : compile design options = .ok result)
    (initial : Array Bool) (inputs : Nat → Array Bool) (time : Nat) :
    circuitTrace result.synthesis.circuit initial inputs time =
      result.plan.trace initial inputs time := by
  induction time with
  | zero => rfl
  | succ time ih =>
    simp only [circuitTrace,Plan.trace,ih,compile_next run]

theorem compile_trace_outputs {design : Design} {options : Synth.Options}
    {result : Result design} (run : compile design options = .ok result)
    (initial : Array Bool) (inputs : Nat → Array Bool) (time : Nat) :
    outputObservations result.synthesis.circuit (inputs time)
        (circuitTrace result.synthesis.circuit initial inputs time) =
      result.plan.outputs (inputs time) (result.plan.trace initial inputs time) := by
  rw [compile_trace run]
  exact compile_observations run _ _

theorem compile_event_trace {design : Design} {options : Synth.Options}
    {result : Result design} (run : compile design options = .ok result)
    (initial : Array Bool) (inputs : Nat → Array Bool) (positiveEdges : Nat → Bool)
    (time : Nat) :
    circuitEventTrace result.synthesis.circuit initial inputs positiveEdges time =
      result.plan.eventTrace initial inputs positiveEdges time := by
  induction time with
  | zero => rfl
  | succ time ih =>
    simp only [circuitEventTrace,Plan.eventTrace,ih,compile_event run]

theorem compile_event_trace_outputs {design : Design} {options : Synth.Options}
    {result : Result design} (run : compile design options = .ok result)
    (initial : Array Bool) (inputs : Nat → Array Bool) (positiveEdges : Nat → Bool)
    (time : Nat) :
    outputObservations result.synthesis.circuit (inputs time)
        (circuitEventTrace result.synthesis.circuit initial inputs positiveEdges time) =
      result.plan.outputs (inputs time) (result.plan.eventTrace initial inputs positiveEdges time) := by
  rw [compile_event_trace run]
  exact compile_observations run _ _

/-- The exact published initial entries constrain precisely the source bits
with explicit initial literals, and impose no other initial-state constraint. -/
theorem compile_initial_compatible {design : Design} {options : Synth.Options}
    {result : Result design} (run : compile design options = .ok result)
    (inputs states : Array Bool) :
    NetlistReadback.circuitInitialCompatible result.synthesis.circuit inputs states ↔
      SequentialSource.sourceInitialCompatible (result.plan.env inputs states)
        (stateBits result.plan.types (Synth.declarationMap design) design.equations.toList) :=
  (compile_correct run inputs states).initials.circuitCompatible

theorem compile_initial_seed {design : Design} {options : Synth.Options}
    {result : Result design} (run : compile design options = .ok result)
    (inputs seed : Array Bool) :
    NetlistReadback.circuitInitialCompatible result.synthesis.circuit inputs (result.plan.initial seed) :=
  (compile_initial_compatible run inputs (result.plan.initial seed)).mpr
    (result.plan.initial_compatible inputs seed)

/-- Declared constants plus an explicit seed give a compatible initial state
and the same circuit/source trace at every finite time. -/
theorem compile_initialized_trace {design : Design} {options : Synth.Options}
    {result : Result design} (run : compile design options = .ok result)
    (seed : Array Bool) (inputs : Nat → Array Bool) :
    NetlistReadback.circuitInitialCompatible result.synthesis.circuit (inputs 0) (result.plan.initial seed) ∧
      ∀ time, circuitTrace result.synthesis.circuit (result.plan.initial seed) inputs time =
        result.plan.trace (result.plan.initial seed) inputs time :=
  ⟨compile_initial_seed run (inputs 0) seed,
    fun time => compile_trace run (result.plan.initial seed) inputs time⟩

end LeanEDA.SequentialSynthesis
