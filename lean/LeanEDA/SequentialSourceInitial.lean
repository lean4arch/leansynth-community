import LeanEDA.SequentialSourceProofs
import LeanEDA.SequentialReadback

/-! Explicit initial annotations, including their independent source seed.
Unannotated state bits remain supplied by the caller; these results impose no
zero-start assumption. -/
namespace LeanEDA.SequentialSource
open Backend Elab SourceSizing SourceEnvironment StateInitialization
open InitializationMaps InputInitialization SequentialSemantics SequentialPhases
open NetlistReadback LoweringCacheProofs

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

/-- The source annotation constrains exactly one bit when an initial value is
present, and imposes no condition when the annotation is absent. -/
def _root_.LeanEDA.SequentialSemantics.StateBitSpec.InitialCompatible
    (spec : StateBitSpec) (env : ValueEnv) : Prop :=
  ∀ value, spec.initial = some value →
    (env spec.width spec.name).getLsbD spec.bit =
      (BitVec.ofNat spec.width value).getLsbD spec.bit

def sourceInitialCompatible (env : ValueEnv) (specs : List StateBitSpec) : Prop :=
  ∀ spec ∈ specs, spec.InitialCompatible env

theorem _root_.LeanEDA.SequentialPhases.InitialDenotes.compatible
    {inputs states : Array Bool} {env : ValueEnv} {ctx : Synth.Context}
    {spec : StateBitSpec} {entry : Wire × Bool}
    (h : InitialDenotes inputs states env ctx spec entry) :
    (contextValues inputs states ctx entry.1 = entry.2) ↔ spec.InitialCompatible env := by
  obtain ⟨value,initial,literal⟩ := h.value
  rw [h.current,literal]
  simp [StateBitSpec.InitialCompatible,initial]

theorem _root_.LeanEDA.SequentialPhases.InitialsDenote.entryBounds
    {inputs states : Array Bool} {env : ValueEnv} {ctx : Synth.Context}
    {specs : List StateBitSpec} {entries : List (Wire × Bool)}
    (h : InitialsDenote inputs states env ctx specs entries) :
    ∀ entry ∈ entries, entry.1 < ctx.builder.circuit.nodes.size := by
  unfold InitialsDenote at h
  generalize specs.filter (fun spec => spec.initial.isSome) = selected at h
  induction h with
  | nil => simp
  | cons head tail ih =>
    intro entry member
    rcases List.mem_cons.mp member with same | later
    · subst entry; exact head.bound
    · exact ih entry later

theorem _root_.LeanEDA.SequentialPhases.InitialsDenote.initialsBounded
    {inputs states : Array Bool} {env : ValueEnv} {ctx : Synth.Context}
    {specs : List StateBitSpec}
    (h : InitialsDenote inputs states env ctx specs ctx.builder.circuit.initialValues.toList) :
    InitialsBounded ctx.builder.circuit := by
  intro entry member
  exact h.entryBounds entry (by simpa using member)

private theorem initialEntries_compatible
    {inputs states : Array Bool} {env : ValueEnv} {ctx : Synth.Context}
    {selected : List StateBitSpec} {entries : List (Wire × Bool)}
    (h : List.Forall₂ (InitialDenotes inputs states env ctx) selected entries) :
    (∀ entry ∈ entries, contextValues inputs states ctx entry.1 = entry.2) ↔
      (∀ spec ∈ selected, spec.InitialCompatible env) := by
  induction h with
  | nil => simp
  | cons head tail ih =>
    simp only [List.mem_cons,forall_eq_or_imp,forall_eq,head.compatible,ih]

theorem _root_.LeanEDA.SequentialPhases.InitialsDenote.compatible
    {inputs states : Array Bool} {env : ValueEnv} {ctx : Synth.Context}
    {specs : List StateBitSpec} {entries : List (Wire × Bool)}
    (h : InitialsDenote inputs states env ctx specs entries) :
    (∀ entry ∈ entries, contextValues inputs states ctx entry.1 = entry.2) ↔
      sourceInitialCompatible env specs := by
  rw [initialEntries_compatible h]
  constructor
  · intro initial spec member value annotation
    exact initial spec (List.mem_filter.mpr ⟨member,by simp [annotation]⟩) value annotation
  · intro initial spec member
    exact initial spec (List.mem_filter.mp member).1

theorem _root_.LeanEDA.SequentialPhases.InitialsDenote.circuitCompatible
    {inputs states : Array Bool} {env : ValueEnv} {ctx : Synth.Context}
    {specs : List StateBitSpec}
    (h : InitialsDenote inputs states env ctx specs ctx.builder.circuit.initialValues.toList) :
    circuitInitialCompatible ctx.builder.circuit inputs states ↔
      sourceInitialCompatible env specs := by
  simpa only [circuitInitialCompatible,Array.mem_toList,
    contextValues,DagProofs.arrayValues] using h.compatible


/-- Reading a valid bit of an independent input/state slice reads the matching
array position, including the established false default beyond a short array. -/
theorem inputSlice_bit (bits : Array Bool) (offset width bit : Nat) (bound : bit < width) :
    (inputSlice bits offset width).getLsbD bit = bits[offset+bit]?.getD false := by
  simp [inputSlice,BitVec.getLsbD_setWidth,BitVec.getLsb_ofBoolListLE,
    List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range bound,bound]
  rw [← BitVec.getLsbD_eq_getElem,BitVec.getLsb_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD,bound]

/-- Source bit specifications use exactly the declaration-width positional
state order. Undeclared equations have width zero in the independent type map
and therefore contribute no positions. -/
theorem stateBits_positional (design : Design) (states : Array Bool) (env : ValueEnv)
    (equations : List Equation) (offset : Nat)
    (agree : StatesAgree states env (stateSignals (Synth.declarationMap design) equations) offset)
    (index : Nat) (spec : StateBitSpec)
    (lookup : (stateBits (SourcePlan.declarationTypes design) (Synth.declarationMap design)
      equations)[index]? = some spec) :
    (env spec.width spec.name).getLsbD spec.bit = states[offset+index]?.getD false := by
  induction equations generalizing offset index spec with
  | nil => simp [stateBits] at lookup
  | cons equation rest ih =>
    simp only [stateBits,List.flatMap_cons] at lookup
    cases clock : equation.clock with
    | none =>
      simp only [equationBits,clock,List.nil_append] at lookup
      simp only [stateSignals,List.filterMap_cons,clock,Option.isSome_none,
        Bool.false_eq_true,if_false] at agree
      exact ih offset agree index spec lookup
    | some clockName =>
      cases declared : (Synth.declarationMap design)[equation.name]? with
      | none =>
        simp only [equationBits,clock,SourcePlan.declarationTypes,declared,
          List.range_zero,List.map_nil,List.nil_append] at lookup
        simp only [stateSignals,List.filterMap_cons,clock,Option.isSome_some,
          if_true,declared] at agree
        exact ih offset agree index spec lookup
      | some declaration =>
        have name := (declarationMap_lookup design declared).2
        have width : (SourcePlan.declarationTypes design equation.name).width = declaration.width := by
          simp only [SourcePlan.declarationTypes,declared]
        have headLength : (equationBits (SourcePlan.declarationTypes design)
            (Synth.declarationMap design) equation).length = declaration.width := by
          simp only [equationBits,clock,List.length_map,List.length_range,width]
        simp only [stateSignals,List.filterMap_cons,clock,Option.isSome_some,
          if_true,declared,StatesAgree] at agree
        by_cases early : index < declaration.width
        · rw [List.getElem?_append_left (by simpa only [headLength] using early)] at lookup
          simp only [equationBits,clock,width,List.getElem?_map,
            List.getElem?_range early,Option.map_some,Option.some.injEq] at lookup
          cases lookup
          change (env declaration.width equation.name).getLsbD index = _
          rw [← name,agree.1]
          exact inputSlice_bit states offset declaration.width index early
        · rw [List.getElem?_append_right (by simpa only [headLength] using Nat.le_of_not_gt early),
            headLength] at lookup
          have tail := ih (offset+declaration.width) agree.2 (index-declaration.width) spec lookup
          simpa only [show offset+declaration.width+(index-declaration.width) = offset+index by omega] using tail

/-- Each initialized position is either its explicit declaration literal or
the caller's seed bit at that same position. -/
theorem Plan.initial_at {design : Design} (plan : Plan design) (seed : Array Bool)
    (index : Nat) (spec : StateBitSpec)
    (lookup : (stateBits plan.types (Synth.declarationMap design)
      design.equations.toList)[index]? = some spec) :
    (plan.initial seed)[index]?.getD false =
      match spec.initial with
      | some value => (BitVec.ofNat spec.width value).getLsbD spec.bit
      | none => seed[index]?.getD false := by
  simp only [Plan.initial,List.getElem?_toArray,List.getElem?_mapIdx,
    lookup,Option.map_some,Option.getD_some]
  rfl

/-- The independently chosen initial state satisfies every explicit source
annotation for all primary inputs. Other state bits remain unrestricted. -/
theorem Plan.initial_compatible {design : Design} (plan : Plan design)
    (inputs seed : Array Bool) :
    sourceInitialCompatible (plan.env inputs (plan.initial seed))
      (stateBits plan.types (Synth.declarationMap design) design.equations.toList) := by
  intro spec member value annotation
  obtain ⟨index,lookup⟩ := List.mem_iff_getElem?.mp member
  have positional := stateBits_positional design (plan.initial seed)
    (plan.env inputs (plan.initial seed)) design.equations.toList 0
    (statesAgree plan inputs (plan.initial seed)) index spec lookup
  simp only [Nat.zero_add] at positional
  rw [positional,plan.initial_at seed index spec lookup,annotation]


/-- Initial selection preserves the full independent source state dimension. -/
theorem Plan.initial_size {design : Design} (plan : Plan design) (seed : Array Bool) :
    (plan.initial seed).size =
      (stateBits plan.types (Synth.declarationMap design) design.equations.toList).length := by
  simp [Plan.initial]

/-- Unannotated current-state bits are the selected seed bits, not an implicit
zero state. The established array default applies only to a missing seed slot. -/
theorem Plan.initial_seed_bit {design : Design} (plan : Plan design)
    (inputs seed : Array Bool) (index : Nat) (spec : StateBitSpec)
    (lookup : (stateBits plan.types (Synth.declarationMap design)
      design.equations.toList)[index]? = some spec) (absent : spec.initial = none) :
    (plan.env inputs (plan.initial seed) spec.width spec.name).getLsbD spec.bit =
      seed[index]?.getD false := by
  have positional := stateBits_positional design (plan.initial seed)
    (plan.env inputs (plan.initial seed)) design.equations.toList 0
    (statesAgree plan inputs (plan.initial seed)) index spec lookup
  simp only [Nat.zero_add] at positional
  rw [positional,plan.initial_at seed index spec lookup,absent]

end LeanEDA.SequentialSource
