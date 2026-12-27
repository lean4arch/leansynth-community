import LeanEDA.SequentialSource
import LeanEDA.SourcePlanProofs

/-! The independent accepted sequential source plan supplies current-state,
primary-input, combinational-equation and clocked-RHS contracts automatically.
No synthesized graph is used to define the reference state machine. -/
namespace LeanEDA.SequentialSource
open Elab SourceSizing SourceEnvironment StateInitialization
open InitializationMaps InputInitialization

theorem sourceModel {design : Design} (plan : Plan design) (inputs states : Array Bool) :
    DesignSourceModel plan.types (plan.env inputs states) design := by
  constructor
  · intro declaration member
    exact (SourcePlanProofs.declarationTypes_member design plan.declarationsUnique member).symm
  · intro declaration declarationMember equation equationMember sameName clock
    have clockNone : equation.clock = none := by
      cases h : equation.clock with
      | none => rfl
      | some value => simp [h] at clock
    have combMember : equation ∈ (combinationalDesign design).equations.toList := by
      simp only [combinationalDesign,Array.mem_toList,Array.mem_filter]
      exact ⟨equationMember,by simp [clockNone]⟩
    obtain ⟨assignment,assignmentMember,matched⟩ := plan.combinationalMatches.1 equation combMember
    have lookup : (Synth.declarationMap (combinationalDesign design))[equation.name]? = some declaration := by
      change (Synth.declarationMap design)[equation.name]? = some declaration
      rw [← sameName]
      exact declarationMap_lookup_member design plan.declarationsUnique declarationMember
    have matched : assignment.name = equation.name ∧ assignment.expr.rtl = equation.rhs ∧
        assignment.width = declaration.width ∧ declaration.dir ≠ some .input := by
      simpa only [SourcePlan.equationMatches,lookup] using matched
    have name : assignment.name = declaration.name := matched.1.trans sameName.symm
    have member : Binding.assign assignment ∈ currentProgram design plan.assignments := by
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨assignment,assignmentMember,rfl⟩
    have value := evaluate_assignment plan.types inputs (currentProgram design plan.assignments)
      (plan.stateEnv states) ((stateProgram design).map Binding.name) plan.ordered assignment member
    change plan.env inputs states assignment.width assignment.name =
      assignment.expr.assign plan.types (plan.env inputs states) assignment.width at value
    refine ⟨assignment.expr,matched.2.1.symm,?_⟩
    have sized := Eq.mp (congrArg
      (fun width => assignment.expr.assign plan.types (plan.env inputs states) width =
        plan.env inputs states width assignment.name) matched.2.2.1) value.symm
    simpa only [name] using sized

theorem inputsAgree {design : Design} (plan : Plan design) (inputs states : Array Bool) :
    InputsAgree inputs (plan.env inputs states) design.signals.toList 0 := by
  apply SourcePlanProofs.inputsAgree_of_inputBindings
  intro name width position member
  exact evaluate_input plan.types inputs (currentProgram design plan.assignments)
    (plan.stateEnv states) ((stateProgram design).map Binding.name) plan.ordered
    name width position (List.mem_append_left _ member)

theorem statesAgree_of_stateBindings (states : Array Bool) (env : ValueEnv)
    (signals : List Signal) (offset : Nat)
    (values : ∀ name width position,
      Binding.input name width position ∈ stateBindings signals offset →
      env width name = inputSlice states position width) :
    StatesAgree states env signals offset := by
  induction signals generalizing offset with
  | nil => trivial
  | cons signal rest ih =>
    constructor
    · exact values signal.name signal.width offset (by simp [stateBindings])
    · apply ih (offset+signal.width)
      intro name width position member
      exact values name width position (List.mem_cons_of_mem _ member)

theorem statesAgree {design : Design} (plan : Plan design) (inputs states : Array Bool) :
    StatesAgree states (plan.env inputs states) (currentSignals design) 0 := by
  apply statesAgree_of_stateBindings
  intro name width position member
  have preserved := evaluate_preserves plan.types inputs (currentProgram design plan.assignments)
    (plan.stateEnv states) ((stateProgram design).map Binding.name) plan.ordered name
    (List.mem_map.mpr ⟨.input name width position,member,rfl⟩) width
  exact preserved.trans (evaluate_input plan.types states (stateProgram design)
    (fun _ _ => 0) [] plan.stateOrdered name width position member)

theorem clockedModel {design : Design} (plan : Plan design) (inputs states : Array Bool) :
    SequentialSemantics.ClockedModel plan.types (plan.env inputs states)
      (plan.next inputs states) design.equations.toList := by
  intro equation member clock
  have matched := plan.clockedMatches equation member clock
  cases lookup : plan.nextExpressions[equation.name]? with
  | none => simp [lookup] at matched
  | some expr =>
    simp only [lookup] at matched
    refine ⟨expr,matched.symm,?_⟩
    intro width
    simp only [Plan.next,lookup]

end LeanEDA.SequentialSource
