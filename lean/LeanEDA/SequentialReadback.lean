import LeanEDA.NetlistReadbackProofs
import LeanEDA.SequentialEvents

/-! Relational transition semantics for the independently parsed NAND/DFF
artifact. No evaluator, source parser, or synthesizer is used to define a parsed
DFF event. The bridge follows from structural certification and live-wire
uniqueness, with all DFF and initial-value bounds stated explicitly. -/
namespace LeanEDA.NetlistReadback
open Backend DagProofs DeadCode SequentialSemantics SequentialEvents
open SequentialPhases LoweringCacheProofs

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- Every metadata reference is a real circuit node. -/
structure FlopBounds (nodeCount : Nat) (flop : DFF) : Prop where
  q : flop.q < nodeCount
  d : flop.d < nodeCount
  clock : flop.clock < nodeCount
  reset : ∀ wire high value, flop.asyncReset = some (wire,high,value) → wire < nodeCount

def FlopsBounded (circuit : Circuit) : Prop :=
  ∀ flop ∈ circuit.flops, FlopBounds circuit.nodes.size flop

def InitialsBounded (circuit : Circuit) : Prop :=
  ∀ entry ∈ circuit.initialValues, entry.1 < circuit.nodes.size

theorem _root_.LeanEDA.SequentialPhases.BitDenotes.flopBounds
    {inputs states : Array Bool} {env next : SourceSizing.ValueEnv}
    {ctx : Synth.Context} {spec : StateBitSpec} {flop : DFF}
    (h : BitDenotes inputs states env next ctx spec flop) :
    FlopBounds ctx.builder.circuit.nodes.size flop := by
  refine ⟨h.qBound,h.dBound,h.clockBound,?_⟩
  intro wire high value actual
  have reset := h.reset
  cases source : spec.reset with
  | none => simp [ResetDenotes,source,actual] at reset
  | some declared =>
    rcases declared with ⟨name,polarity,literal⟩
    simp only [ResetDenotes,source,actual] at reset
    exact reset.1

theorem _root_.LeanEDA.SequentialPhases.BitsDenote.flopBounds
    {inputs states : Array Bool} {env next : SourceSizing.ValueEnv}
    {ctx : Synth.Context} {specs : List StateBitSpec} {flops : List DFF}
    (h : BitsDenote inputs states env next ctx specs flops) :
    ∀ flop ∈ flops, FlopBounds ctx.builder.circuit.nodes.size flop := by
  induction h with
  | nil => simp
  | cons head tail ih =>
    intro flop member
    rcases List.mem_cons.mp member with same | later
    · subst flop; exact head.flopBounds
    · exact ih flop later

theorem _root_.LeanEDA.SequentialPhases.BitsDenote.flopsBounded
    {inputs states : Array Bool} {env next : SourceSizing.ValueEnv}
    {ctx : Synth.Context} {specs : List StateBitSpec}
    (h : BitsDenote inputs states env next ctx specs ctx.builder.circuit.flops.toList) :
    FlopsBounded ctx.builder.circuit := by
  intro flop member
  exact h.flopBounds flop (by simpa using member)

/-- Independent meaning of a parsed DFF at a positive-edge update. -/
def FlopView.nextValue (flop : FlopView) (values : Nat → Bool) : Bool :=
  match flop.asyncReset with
  | none => values flop.d
  | some (wire,high,value) => if values wire == high then value else values flop.d

/-- Independent meaning of a parsed DFF at a supplied abstract event. -/
def FlopView.eventValue (flop : FlopView) (values : Nat → Bool)
    (positiveEdge : Bool) : Bool :=
  let ordinary := if positiveEdge then values flop.d else values flop.q
  match flop.asyncReset with
  | none => ordinary
  | some (wire,high,value) => if values wire == high then value else ordinary

def Document.nextValues (doc : Document) (values : Nat → Bool) : Array Bool :=
  doc.flops.map (fun flop => flop.nextValue values)

def Document.eventValues (doc : Document) (values : Nat → Bool)
    (positiveEdge : Bool) : Array Bool :=
  doc.flops.map (fun flop => flop.eventValue values positiveEdge)

def Document.InitialCompatible (doc : Document) (values : Nat → Bool) : Prop :=
  ∀ entry ∈ doc.initialValues, values entry.1 = entry.2

def circuitInitialCompatible (circuit : Circuit) (inputs states : Array Bool) : Prop :=
  ∀ entry ∈ circuit.initialValues,
    arrayValues (Backend.evaluate circuit inputs states) entry.1 = entry.2

theorem FlopView.eventValue_edge (flop : FlopView) (values : Nat → Bool) :
    flop.eventValue values true = flop.nextValue values := by
  cases reset : flop.asyncReset <;> simp [FlopView.eventValue,FlopView.nextValue,reset]

theorem Document.eventValues_edge (doc : Document) (values : Nat → Bool) :
    doc.eventValues values true = doc.nextValues values := by
  simp only [Document.eventValues,Document.nextValues,FlopView.eventValue_edge]

/-- A certified parsed model agrees with the actual evaluator at every live
node, including DFF controls and initial-value roots, not only output ports. -/
theorem Certified.live_value_correct {c : Circuit} {text : String}
    (certified : Certified c text) (inputs states : Array Bool) (values : Nat → Bool)
    (realizes : certified.document.Realizes values)
    (leaves : certified.document.LeavesAgree values (arrayValues (Backend.evaluate c inputs states)))
    (wire : Nat) (bound : wire < c.nodes.size) (live : Live (liveNodes c) wire) :
    values wire = arrayValues (Backend.evaluate c inputs states) wire := by
  rw [certified.exact] at realizes leaves
  exact live_evaluate_eq c (liveNodes c) certified.topological_circuit
    (liveNodes_closed c certified.topological_circuit) inputs states values
    (project_partialRealizes c values realizes) (project_leaves c _ _ leaves)
    wire bound live

theorem Certified.flop_event_correct {c : Circuit} {text : String}
    (certified : Certified c text) (inputs states : Array Bool) (values : Nat → Bool)
    (realizes : certified.document.Realizes values)
    (leaves : certified.document.LeavesAgree values (arrayValues (Backend.evaluate c inputs states)))
    (flop : DFF) (member : flop ∈ c.flops) (bounds : FlopBounds c.nodes.size flop)
    (positiveEdge : Bool) :
    (⟨flop.q,flop.d,flop.clock,flop.asyncReset⟩ : FlopView).eventValue values positiveEdge =
      flopEvent (arrayValues (Backend.evaluate c inputs states)) positiveEdge flop := by
  have q := certified.live_value_correct inputs states values realizes leaves flop.q bounds.q
    (liveNodes_flop c flop member flop.q (by simp) bounds.q)
  have d := certified.live_value_correct inputs states values realizes leaves flop.d bounds.d
    (liveNodes_flop c flop member flop.d (by simp) bounds.d)
  cases reset : flop.asyncReset with
  | none => simp only [FlopView.eventValue,flopEvent,reset,q,d]
  | some resetValue =>
    rcases resetValue with ⟨wire,high,value⟩
    have bound := bounds.reset wire high value reset
    have r := certified.live_value_correct inputs states values realizes leaves wire bound
      (liveNodes_flop c flop member wire (by simp [reset]) bound)
    simp only [FlopView.eventValue,flopEvent,reset,q,d,r]

/-- Every parsed DFF follows the same simultaneous event as the retained gate
circuit, for every current input/state valuation and both event kinds. -/
theorem Certified.event_correct {c : Circuit} {text : String}
    (certified : Certified c text) (inputs states : Array Bool) (values : Nat → Bool)
    (realizes : certified.document.Realizes values)
    (leaves : certified.document.LeavesAgree values (arrayValues (Backend.evaluate c inputs states)))
    (bounds : FlopsBounded c) (positiveEdge : Bool) :
    certified.document.eventValues values positiveEdge =
      circuitEvent c inputs states positiveEdge := by
  rw [certified.exact]
  change (c.flops.map (fun flop =>
    (⟨flop.q,flop.d,flop.clock,flop.asyncReset⟩ : FlopView))).map
      (fun flop => flop.eventValue values positiveEdge) = _
  rw [Array.map_map]
  apply Array.map_congr_left
  intro flop member
  exact certified.flop_event_correct inputs states values realizes leaves flop member
    (bounds flop member) positiveEdge

theorem Certified.next_correct {c : Circuit} {text : String}
    (certified : Certified c text) (inputs states : Array Bool) (values : Nat → Bool)
    (realizes : certified.document.Realizes values)
    (leaves : certified.document.LeavesAgree values (arrayValues (Backend.evaluate c inputs states)))
    (bounds : FlopsBounded c) :
    certified.document.nextValues values = circuitNext c inputs states := by
  rw [← Document.eventValues_edge,← circuitEvent_edge]
  exact certified.event_correct inputs states values realizes leaves bounds true

/-- Explicit initial annotations transport across the parsed artifact relation.
No constraint is introduced for an unannotated state bit. -/
theorem Certified.initial_compatible {c : Circuit} {text : String}
    (certified : Certified c text) (inputs states : Array Bool) (values : Nat → Bool)
    (realizes : certified.document.Realizes values)
    (leaves : certified.document.LeavesAgree values (arrayValues (Backend.evaluate c inputs states)))
    (bounds : InitialsBounded c) :
    certified.document.InitialCompatible values ↔ circuitInitialCompatible c inputs states := by
  unfold Document.InitialCompatible circuitInitialCompatible
  have members : certified.document.initialValues = c.initialValues := by
    rw [certified.exact]; rfl
  rw [members]
  have equality : ∀ entry ∈ c.initialValues,
      values entry.1 = arrayValues (Backend.evaluate c inputs states) entry.1 := by
    intro entry member
    exact certified.live_value_correct inputs states values realizes leaves entry.1
      (bounds entry member) (liveNodes_initial c entry.1 entry.2 member (bounds entry member))
  constructor
  · intro initial entry member
    exact (equality entry member).symm.trans (initial entry member)
  · intro initial entry member
    exact (equality entry member).trans (initial entry member)

end LeanEDA.NetlistReadback
