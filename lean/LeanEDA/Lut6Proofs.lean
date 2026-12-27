import LeanEDA.Lut6Certificate
import LeanEDA.SequentialSynthesis

/-! General correctness of any accepted LUT6 cover. Truth-table correctness is
provided by the executable cone checker; cover dependencies are strictly below
their cell outputs. The conclusions quantify over every mapped gate realization
with the same source leaves, and include non-vacuous event-trace existence. -/
namespace LeanEDA.Lut6Proofs
open Backend DagProofs Lut6Certificate Lut6Tables
open SequentialEvents SequentialSynthesis CombinationalModuleProofs

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def Realizes (circuit : Lut6.Circuit) (values : Wire → Bool) : Prop :=
  ∀ cell ∈ circuit.cells.toList, values cell.output = cell.value values

/-- All original constants, primary inputs and old-state leaves keep their
identities. The relation does not constrain removed original NAND nodes. -/
def LeavesAgree (source : Backend.Circuit) (left right : Wire → Bool) : Prop :=
  ∀ wire node, source.nodes[wire]? = some node → Lut6.isLeaf node = true → left wire = right wire

theorem LeavesAgree.refl (source : Backend.Circuit) (values : Wire → Bool) :
    LeavesAgree source values values := fun _ _ _ _ => rfl

theorem cell_value_congr (cell : Lut6.Cell) (left right : Wire → Bool)
    (agree : ∀ pin ∈ cell.inputs.toList, left pin = right pin) :
    cell.value left = cell.value right := by
  unfold Lut6.Cell.value Lut6.Cell.index
  congr 2
  exact List.map_congr_left agree

/-- Every available wire agrees. The induction follows mapped cut edges,
which may skip arbitrarily many source NANDs while remaining decreasing. -/
theorem _root_.LeanEDA.Lut6Certificate.Certified.available_value_correct {circuit : Lut6.Circuit} (cert : Certified circuit)
    (left right : Wire → Bool) (mapped : Realizes circuit left)
    (source : DagProofs.Realizes circuit.source.nodes right)
    (leaves : LeavesAgree circuit.source left right)
    (wire : Wire) (available : Available circuit.source cert.drivers.map wire) :
    left wire = right wire := by
  induction wire using Nat.strongRecOn with
  | ind wire ih =>
    cases lookup : circuit.source.nodes[wire]? with
    | none => simp [Available,lookup] at available
    | some node =>
      cases node with
      | const value => exact leaves wire (.const value) lookup rfl
      | input name bit => exact leaves wire (.input name bit) lookup rfl
      | state name bit => exact leaves wire (.state name bit) lookup rfl
      | nand a b =>
        cases driver : cert.drivers.map[wire]? with
        | none => simp [Available,lookup,driver] at available
        | some cell =>
          obtain ⟨member,output,correct⟩ := cert.driver_correct wire cell driver
          have pins := (cert.covered.2.1 cell member).2
          have agreement : ∀ pin ∈ cell.inputs.toList, left pin = right pin := by
            intro pin hp
            have facts := pins pin hp
            exact ih pin (by simpa only [output] using facts.1) facts.2
          calc
            left wire = left cell.output := congrArg left output.symm
            _ = cell.value left := mapped cell member
            _ = cell.value right := cell_value_congr cell left right agreement
            _ = right cell.output := correct right source
            _ = right wire := congrArg right output

theorem _root_.LeanEDA.Lut6Certificate.Certified.root_value_correct {circuit : Lut6.Circuit} (cert : Certified circuit)
    (left right : Wire → Bool) (mapped : Realizes circuit left)
    (source : DagProofs.Realizes circuit.source.nodes right)
    (leaves : LeavesAgree circuit.source left right)
    (wire : Wire) (root : wire ∈ Backend.liveRoots circuit.source) :
    left wire = right wire :=
  cert.available_value_correct left right mapped source leaves wire (cert.root_available wire root)

theorem output_root (source : Backend.Circuit) (port : Port) (member : port ∈ source.outputs.toList)
    (wire : Wire) (bit : wire ∈ port.bus.bits.toList) :
    wire ∈ Backend.liveRoots source := by
  apply List.mem_append_left
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨port,member,bit⟩

theorem flop_root (source : Backend.Circuit) (flop : DFF) (member : flop ∈ source.flops.toList)
    (wire : Wire)
    (bit : wire ∈ [flop.q,flop.d,flop.clock] ++
      (match flop.asyncReset with | none => [] | some (wire,_,_) => [wire])) :
    wire ∈ Backend.liveRoots source := by
  apply List.mem_append_left
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨flop,member,bit⟩

theorem initial_root (source : Backend.Circuit) (entry : Wire × Bool)
    (member : entry ∈ source.initialValues.toList) : entry.1 ∈ Backend.liveRoots source := by
  apply List.mem_append_right
  exact List.mem_map.mpr ⟨entry,member,rfl⟩

def observations (circuit : Lut6.Circuit) (values : Wire → Bool) : List (String × Nat × Nat) :=
  circuit.source.outputs.toList.map (fun port => (port.name,port.bus.width,(port.bus.value values).toNat))

def eventObservations (circuit : Lut6.Circuit) (values : Wire → Bool) (edge : Bool) : Array Bool :=
  circuit.source.flops.map (flopEvent values edge)

def InitialCompatible (circuit : Lut6.Circuit) (values : Wire → Bool) : Prop :=
  ∀ entry ∈ circuit.source.initialValues.toList, values entry.1 = entry.2

theorem _root_.LeanEDA.Lut6Certificate.Certified.observations_correct {circuit : Lut6.Circuit} (cert : Certified circuit)
    (left right : Wire → Bool) (mapped : Realizes circuit left)
    (source : DagProofs.Realizes circuit.source.nodes right)
    (leaves : LeavesAgree circuit.source left right) :
    observations circuit left = observations circuit right := by
  apply List.map_congr_left
  intro port member
  have bus : port.bus.value left = port.bus.value right := by
    unfold Bus.value
    congr 2
    apply List.map_congr_left
    intro wire bit
    exact cert.root_value_correct left right mapped source leaves wire
      (output_root circuit.source port member wire bit)
  rw [bus]

theorem _root_.LeanEDA.Lut6Certificate.Certified.events_correct {circuit : Lut6.Circuit} (cert : Certified circuit)
    (left right : Wire → Bool) (mapped : Realizes circuit left)
    (source : DagProofs.Realizes circuit.source.nodes right)
    (leaves : LeavesAgree circuit.source left right) (edge : Bool) :
    eventObservations circuit left edge = eventObservations circuit right edge := by
  apply Array.map_congr_left
  intro flop member
  have hmem : flop ∈ circuit.source.flops.toList := by simpa using member
  have q := cert.root_value_correct left right mapped source leaves flop.q
    (flop_root circuit.source flop hmem flop.q (by simp))
  have d := cert.root_value_correct left right mapped source leaves flop.d
    (flop_root circuit.source flop hmem flop.d (by simp))
  cases reset : flop.asyncReset with
  | none => simp only [flopEvent,reset,q,d]
  | some value =>
    rcases value with ⟨wire,high,value⟩
    have r := cert.root_value_correct left right mapped source leaves wire
      (flop_root circuit.source flop hmem wire (by simp [reset]))
    simp only [flopEvent,reset,q,d,r]

theorem _root_.LeanEDA.Lut6Certificate.Certified.initial_compatible {circuit : Lut6.Circuit} (cert : Certified circuit)
    (left right : Wire → Bool) (mapped : Realizes circuit left)
    (source : DagProofs.Realizes circuit.source.nodes right)
    (leaves : LeavesAgree circuit.source left right) :
    InitialCompatible circuit left ↔ InitialCompatible circuit right := by
  have same : ∀ entry ∈ circuit.source.initialValues.toList, left entry.1 = right entry.1 := by
    intro entry member
    exact cert.root_value_correct left right mapped source leaves entry.1
      (initial_root circuit.source entry member)
  constructor
  · intro initial entry member
    rw [← same entry member]
    exact initial entry member
  · intro initial entry member
    rw [same entry member]
    exact initial entry member

/-- The source evaluation itself is a satisfying LUT model. This establishes
existence independently of the optimized target's standalone evaluator. -/
theorem _root_.LeanEDA.Lut6Certificate.Certified.realizes_source {circuit : Lut6.Circuit} (cert : Certified circuit)
    (values : Wire → Bool) (source : DagProofs.Realizes circuit.source.nodes values) :
    Realizes circuit values :=
  fun cell member => (cert.complete cell member values source).symm

theorem _root_.LeanEDA.Lut6Certificate.Certified.realizes_evaluate {circuit : Lut6.Circuit} (cert : Certified circuit)
    (inputs states : Array Bool) :
    Realizes circuit (DagProofs.arrayValues (Backend.evaluate circuit.source inputs states)) :=
  cert.realizes_source _ (DagProofs.evaluate_realizes _ _ _ cert.topological)

theorem _root_.LeanEDA.Lut6Certificate.Certified.outputs_correct {circuit : Lut6.Circuit} (cert : Certified circuit)
    (inputs states : Array Bool) (values : Wire → Bool) (mapped : Realizes circuit values)
    (leaves : LeavesAgree circuit.source values
      (DagProofs.arrayValues (Backend.evaluate circuit.source inputs states))) :
    observations circuit values = outputObservations circuit.source inputs states :=
  cert.observations_correct values _ mapped
    (DagProofs.evaluate_realizes _ _ _ cert.topological) leaves

theorem _root_.LeanEDA.Lut6Certificate.Certified.event_correct {circuit : Lut6.Circuit} (cert : Certified circuit)
    (inputs states : Array Bool) (values : Wire → Bool) (mapped : Realizes circuit values)
    (leaves : LeavesAgree circuit.source values
      (DagProofs.arrayValues (Backend.evaluate circuit.source inputs states))) (edge : Bool) :
    eventObservations circuit values edge = circuitEvent circuit.source inputs states edge :=
  cert.events_correct values _ mapped (DagProofs.evaluate_realizes _ _ _ cert.topological) leaves edge

theorem _root_.LeanEDA.Lut6Certificate.Certified.model_exists {circuit : Lut6.Circuit} (cert : Certified circuit)
    (inputs states : Array Bool) :
    ∃ values, Realizes circuit values ∧
      LeavesAgree circuit.source values (DagProofs.arrayValues (Backend.evaluate circuit.source inputs states)) ∧
      observations circuit values = outputObservations circuit.source inputs states ∧
      ∀ edge, eventObservations circuit values edge = circuitEvent circuit.source inputs states edge := by
  let values := DagProofs.arrayValues (Backend.evaluate circuit.source inputs states)
  have mapped := cert.realizes_evaluate inputs states
  have leaves := LeavesAgree.refl circuit.source values
  exact ⟨values,mapped,leaves,cert.outputs_correct inputs states values mapped leaves,
    fun edge => cert.event_correct inputs states values mapped leaves edge⟩

structure EventTrace (circuit : Lut6.Circuit) (initial : Array Bool)
    (inputs : Nat → Array Bool) (edges : Nat → Bool)
    (states : Nat → Array Bool) (values : Nat → Wire → Bool) : Prop where
  start : states 0 = initial
  realizes : ∀ time, Realizes circuit (values time)
  leaves : ∀ time, LeavesAgree circuit.source (values time)
    (DagProofs.arrayValues (Backend.evaluate circuit.source (inputs time) (states time)))
  transition : ∀ time, states (time+1) = eventObservations circuit (values time) (edges time)

theorem _root_.LeanEDA.Lut6Certificate.Certified.event_trace {circuit : Lut6.Circuit} (cert : Certified circuit)
    (initial : Array Bool) (inputs : Nat → Array Bool) (edges : Nat → Bool)
    (states : Nat → Array Bool) (values : Nat → Wire → Bool)
    (trace : EventTrace circuit initial inputs edges states values) (time : Nat) :
    states time = circuitEventTrace circuit.source initial inputs edges time := by
  induction time with
  | zero => exact trace.start
  | succ time ih =>
    rw [trace.transition time,cert.event_correct (inputs time) (states time) (values time)
      (trace.realizes time) (trace.leaves time) (edges time),ih]
    rfl

theorem _root_.LeanEDA.Lut6Certificate.Certified.event_trace_outputs {circuit : Lut6.Circuit} (cert : Certified circuit)
    (initial : Array Bool) (inputs : Nat → Array Bool) (edges : Nat → Bool)
    (states : Nat → Array Bool) (values : Nat → Wire → Bool)
    (trace : EventTrace circuit initial inputs edges states values) (time : Nat) :
    observations circuit (values time) = outputObservations circuit.source (inputs time)
      (circuitEventTrace circuit.source initial inputs edges time) := by
  rw [cert.outputs_correct (inputs time) (states time) (values time)
    (trace.realizes time) (trace.leaves time),cert.event_trace initial inputs edges states values trace time]

theorem _root_.LeanEDA.Lut6Certificate.Certified.event_trace_exists {circuit : Lut6.Circuit} (cert : Certified circuit)
    (initial : Array Bool) (inputs : Nat → Array Bool) (edges : Nat → Bool) :
    ∃ states values, EventTrace circuit initial inputs edges states values ∧
      (∀ time, states time = circuitEventTrace circuit.source initial inputs edges time) ∧
      (∀ time, observations circuit (values time) = outputObservations circuit.source (inputs time)
        (circuitEventTrace circuit.source initial inputs edges time)) := by
  let states := circuitEventTrace circuit.source initial inputs edges
  let values := fun time => DagProofs.arrayValues (Backend.evaluate circuit.source (inputs time) (states time))
  have mapped := fun time => cert.realizes_evaluate (inputs time) (states time)
  have leaves := fun time => LeavesAgree.refl circuit.source (values time)
  have trace : EventTrace circuit initial inputs edges states values := by
    refine ⟨rfl,mapped,leaves,?_⟩
    intro time
    exact (cert.event_correct (inputs time) (states time) (values time)
      (mapped time) (leaves time) (edges time)).symm
  exact ⟨states,values,trace,fun _ => rfl,
    fun time => cert.event_trace_outputs initial inputs edges states values trace time⟩

end LeanEDA.Lut6Proofs
