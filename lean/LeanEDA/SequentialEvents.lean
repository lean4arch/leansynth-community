import LeanEDA.SequentialPhases

/-! An explicit common-clock event abstraction. A Boolean marks an externally
supplied positive-edge event. Active asynchronous reset has priority, including
events without a clock edge; otherwise no-edge events retain the old q value.
This model makes no claim about detecting edges from an IEEE waveform or about
event-queue scheduling. -/
namespace LeanEDA.SequentialEvents
open Backend Elab SourceSizing SequentialSemantics SequentialPhases
open LoweringCacheProofs

def _root_.LeanEDA.SequentialSemantics.StateBitSpec.eventValue (spec : StateBitSpec) (env next : ValueEnv)
    (positiveEdge : Bool) : Bool :=
  let ordinary := if positiveEdge then (next spec.width spec.name).getLsbD spec.bit
    else (env spec.width spec.name).getLsbD spec.bit
  match spec.reset with
  | none => ordinary
  | some (name,high,value) =>
      if (env 1 name).getLsbD 0 == high then
        (BitVec.ofNat spec.width value).getLsbD spec.bit
      else ordinary

def flopEvent (values : Wire → Bool) (positiveEdge : Bool) (flop : DFF) : Bool :=
  let ordinary := if positiveEdge then values flop.d else values flop.q
  match flop.asyncReset with
  | none => ordinary
  | some (wire,high,value) => if values wire == high then value else ordinary

def sourceEvent (types : TypeEnv) (declarations : Std.HashMap String Signal)
    (equations : List Equation) (env next : ValueEnv) (positiveEdge : Bool) : Array Bool :=
  ((stateBits types declarations equations).map
    (fun spec => spec.eventValue env next positiveEdge)).toArray

def circuitEvent (circuit : Circuit) (inputs states : Array Bool)
    (positiveEdge : Bool) : Array Bool :=
  let values := Backend.evaluate circuit inputs states
  circuit.flops.map (flopEvent (fun wire => values[wire]?.getD false) positiveEdge)

theorem _root_.LeanEDA.SequentialSemantics.StateBitSpec.eventValue_edge (spec : StateBitSpec) (env next : ValueEnv) :
    spec.eventValue env next true = spec.nextValue env next := by
  cases reset : spec.reset <;> simp [StateBitSpec.eventValue,StateBitSpec.nextValue,reset]

theorem flopEvent_edge (values : Wire → Bool) (flop : DFF) :
    flopEvent values true flop = flopNext values flop := by
  cases reset : flop.asyncReset <;> simp [flopEvent,flopNext,reset]

theorem sourceEvent_edge (types : TypeEnv) (declarations : Std.HashMap String Signal)
    (equations : List Equation) (env next : ValueEnv) :
    sourceEvent types declarations equations env next true =
      sourceNext types declarations equations env next := by
  simp only [sourceEvent,sourceNext,StateBitSpec.eventValue_edge]

theorem circuitEvent_edge (circuit : Circuit) (inputs states : Array Bool) :
    circuitEvent circuit inputs states true = circuitNext circuit inputs states := by
  simp only [circuitEvent,circuitNext]
  congr 1

theorem flopEvent_hold (values : Wire → Bool) (flop : DFF)
    (inactive : ∀ wire high value, flop.asyncReset = some (wire,high,value) →
      (values wire == high) = false) :
    flopEvent values false flop = values flop.q := by
  cases reset : flop.asyncReset with
  | none => simp [flopEvent,reset]
  | some resetValue =>
    rcases resetValue with ⟨wire,high,value⟩
    simp [flopEvent,reset,inactive wire high value reset]

theorem flopEvent_reset (values : Wire → Bool) (flop : DFF) (positiveEdge : Bool)
    (wire : Wire) (high value : Bool)
    (reset : flop.asyncReset = some (wire,high,value)) (active : values wire = high) :
    flopEvent values positiveEdge flop = value := by
  simp [flopEvent,reset,active]

theorem _root_.LeanEDA.SequentialPhases.BitDenotes.eventValue {inputs states : Array Bool} {env next : ValueEnv}
    {ctx : Synth.Context} {spec : StateBitSpec} {flop : DFF}
    (h : BitDenotes inputs states env next ctx spec flop) (positiveEdge : Bool) :
    flopEvent (contextValues inputs states ctx) positiveEdge flop =
      spec.eventValue env next positiveEdge := by
  have hr := h.reset
  cases hs : spec.reset with
  | none =>
    cases hf : flop.asyncReset with
    | none => simp only [flopEvent,StateBitSpec.eventValue,hs,hf,h.dValue,h.qValue]
    | some value => simp [ResetDenotes,hs,hf] at hr
  | some reset =>
    rcases reset with ⟨name,high,value⟩
    cases hf : flop.asyncReset with
    | none => simp [ResetDenotes,hs,hf] at hr
    | some actual =>
      rcases actual with ⟨wire,polarity,bitValue⟩
      simp only [ResetDenotes,hs,hf] at hr
      simp only [flopEvent,StateBitSpec.eventValue,hs,hf,
        hr.2.1,hr.2.2.1,hr.2.2.2,h.dValue,h.qValue]

theorem _root_.LeanEDA.SequentialPhases.BitsDenote.eventValues {inputs states : Array Bool} {env next : ValueEnv}
    {ctx : Synth.Context} {specs : List StateBitSpec} {flops : List DFF}
    (h : BitsDenote inputs states env next ctx specs flops) (positiveEdge : Bool) :
    flops.map (flopEvent (contextValues inputs states ctx) positiveEdge) =
      specs.map (fun spec => spec.eventValue env next positiveEdge) := by
  induction h with
  | nil => rfl
  | cons head tail ih => simp only [List.map_cons,head.eventValue positiveEdge,ih]

end LeanEDA.SequentialEvents
