import LeanEDA.AigChecked
import LeanEDA.Lut6Proofs

/-! The admitted AIG graph preserves every external output, simultaneous DFF
event, explicit initialization constraint, and finite abstract event trace.
These theorems use the production Backend evaluator on both graphs. -/
namespace LeanEDA.AigCertificate
open Backend DagProofs Aig SequentialEvents SequentialSynthesis CombinationalModuleProofs

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem remapBus_width (image : Array Wire) (bus : Bus) :
    (remapBus image bus).width = bus.width := by
  simp [remapBus,Bus.ofArray,Bus.bits]

theorem remapBus_bits (image : Array Wire) (bus : Bus) :
    (remapBus image bus).bits = bus.bits.map (imageAt image) := by
  rfl

theorem Certified.output_correct {source : Backend.Circuit} (cert : Certified source)
    (inputs states : Array Bool) :
    outputObservations cert.circuit inputs states = outputObservations source inputs states := by
  have ports := congrArg Backend.Circuit.outputs cert.shape
  simp only [rewire] at ports
  unfold outputObservations
  rw [ports,Array.toList_map,List.map_map]
  apply List.map_congr_left
  intro port member
  have values : (remapBus cert.image port.bus).bits.toList.map
        (arrayValues (Backend.evaluate cert.circuit inputs states)) =
      port.bus.bits.toList.map (arrayValues (Backend.evaluate source inputs states)) := by
    rw [remapBus_bits,Array.toList_map,List.map_map]
    apply List.map_congr_left
    intro wire bit
    exact cert.evaluate_eq inputs states wire
      (cert.rootsBound wire (Lut6Proofs.output_root source port member wire bit))
  simp only [Function.comp_apply,remapPort,portValue,BackendWordProofs.busWord,
    remapBus_width,values]
  rw [remapBus_width]

theorem Certified.event_correct {source : Backend.Circuit} (cert : Certified source)
    (inputs states : Array Bool) (edge : Bool) :
    circuitEvent cert.circuit inputs states edge = circuitEvent source inputs states edge := by
  have flops := congrArg Backend.Circuit.flops cert.shape
  simp only [rewire] at flops
  unfold circuitEvent
  rw [flops,Array.map_map]
  apply Array.map_congr_left
  intro flop member
  have member : flop ∈ source.flops.toList := by simpa using member
  have q := cert.evaluate_eq inputs states flop.q
    (cert.rootsBound flop.q (Lut6Proofs.flop_root source flop member flop.q (by simp)))
  have d := cert.evaluate_eq inputs states flop.d
    (cert.rootsBound flop.d (Lut6Proofs.flop_root source flop member flop.d (by simp)))
  cases reset : flop.asyncReset with
  | none => simpa only [Function.comp_apply,remapFlop,flopEvent,reset,Option.map_none] using
      (show (if edge then arrayValues (Backend.evaluate cert.circuit inputs states) (imageAt cert.image flop.d)
        else arrayValues (Backend.evaluate cert.circuit inputs states) (imageAt cert.image flop.q)) =
        (if edge then arrayValues (Backend.evaluate source inputs states) flop.d
        else arrayValues (Backend.evaluate source inputs states) flop.q) by rw [q,d])
  | some value =>
    rcases value with ⟨wire,high,value⟩
    have r := cert.evaluate_eq inputs states wire
      (cert.rootsBound wire (Lut6Proofs.flop_root source flop member wire (by simp [reset])))
    change arrayValues (Backend.evaluate cert.circuit inputs states) (imageAt cert.image wire) = _ at r
    simp only [Function.comp_apply,remapFlop,flopEvent,reset,Option.map_some]
    change (if arrayValues (Backend.evaluate cert.circuit inputs states) (imageAt cert.image wire) == high
      then value else if edge then arrayValues (Backend.evaluate cert.circuit inputs states) (imageAt cert.image flop.d)
      else arrayValues (Backend.evaluate cert.circuit inputs states) (imageAt cert.image flop.q)) = _
    rw [r,q,d]
    rfl

theorem Certified.trace_correct {source : Backend.Circuit} (cert : Certified source)
    (seed : Array Bool) (inputs : Nat → Array Bool) (edges : Nat → Bool) (time : Nat) :
    circuitEventTrace cert.circuit seed inputs edges time = circuitEventTrace source seed inputs edges time := by
  induction time with
  | zero => rfl
  | succ time ih => simp only [circuitEventTrace,ih,cert.event_correct]

theorem Certified.trace_outputs {source : Backend.Circuit} (cert : Certified source)
    (seed : Array Bool) (inputs : Nat → Array Bool) (edges : Nat → Bool) (time : Nat) :
    outputObservations cert.circuit (inputs time) (circuitEventTrace cert.circuit seed inputs edges time) =
      outputObservations source (inputs time) (circuitEventTrace source seed inputs edges time) := by
  rw [cert.trace_correct,cert.output_correct]

theorem Certified.initial_compatible {source : Backend.Circuit} (cert : Certified source)
    (inputs states : Array Bool) :
    NetlistReadback.circuitInitialCompatible cert.circuit inputs states ↔
      NetlistReadback.circuitInitialCompatible source inputs states := by
  have entries := congrArg Backend.Circuit.initialValues cert.shape
  simp only [rewire] at entries
  unfold NetlistReadback.circuitInitialCompatible
  rw [entries]
  simp only [← Array.mem_toList_iff,Array.toList_map,List.forall_mem_map]
  apply forall_congr'
  intro entry
  apply forall_congr'
  intro member
  rw [cert.evaluate_eq inputs states entry.1
    (cert.rootsBound entry.1 (Lut6Proofs.initial_root source entry member))]

end LeanEDA.AigCertificate
