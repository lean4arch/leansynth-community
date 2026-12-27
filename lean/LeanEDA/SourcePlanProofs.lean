import LeanEDA.SourcePlan
import LeanEDA.CombinationalModuleProofs

/-! Accepted source plans automatically supply the independent source model
and positional input agreement required by the complete module theorem.
Plan evaluation reads the original input array and the independent SourceExpr
semantics. The conclusions refer to the actual production synthesis result.
No theorem asserts that planning or synthesis succeeds for every RTL design. -/
namespace LeanEDA.SourcePlanProofs
open Backend Synth Elab SourceSizing SourceEnvironment SourcePlan
open InitializationMaps InputInitialization CombinationalPhases
open CombinationalModuleProofs

/-- Unique original declarations determine precisely the source types used by
the plan, through the same declaration map as the production initializer. -/
theorem declarationTypes_member (design : Design)
    (unique : (design.signals.toList.map Signal.name).Nodup)
    {declaration : Signal} (member : declaration ∈ design.signals) :
    declarationTypes design declaration.name =
      (⟨declaration.width,declaration.signed⟩ : WordIR.Ty) := by
  simp only [declarationTypes,declarationMap_lookup_member design unique member]

/-- The generated input-binding list has exactly the positional layout used
by InputsAgree, including intervening non-input declarations and zero widths. -/
theorem inputsAgree_of_inputBindings (inputs : Array Bool) (env : ValueEnv)
    (signals : List Signal) (offset : Nat)
    (values : ∀ name width position,
      Binding.input name width position ∈ inputBindings signals offset →
      env width name = inputSlice inputs position width) :
    InputsAgree inputs env signals offset := by
  induction signals generalizing offset with
  | nil => trivial
  | cons signal rest ih =>
    by_cases isInput : signal.dir == some .input
    · simp only [InputsAgree,isInput,if_true]
      constructor
      · exact values signal.name signal.width offset (by simp [inputBindings,isInput])
      · apply ih (offset+signal.width)
        intro name width position member
        exact values name width position (by
          simp only [inputBindings,isInput,if_true]
          exact List.mem_cons_of_mem _ member)
    · simp only [InputsAgree,isInput,if_false]
      apply ih offset
      intro name width position member
      exact values name width position (by simpa only [inputBindings,isInput,if_false] using member)

/-- Every accepted plan evaluates to a source model on the original design
arrays. No source equation is a caller-supplied semantic assumption. -/
theorem sourceModel {design : Design} (plan : Plan design) (inputs : Array Bool) :
    DesignSourceModel plan.types (plan.env inputs) design := by
  constructor
  · intro declaration member
    exact (declarationTypes_member design plan.declarationsUnique member).symm
  · intro declaration declarationMember equation equationMember sameName _clock
    obtain ⟨assignment,assignmentMember,matched⟩ :=
      plan.matches.1 equation (by simpa using equationMember)
    have lookup : (declarationMap design)[equation.name]? = some declaration := by
      rw [← sameName]
      exact declarationMap_lookup_member design plan.declarationsUnique declarationMember
    have matched : assignment.name = equation.name ∧ assignment.expr.rtl = equation.rhs ∧
        assignment.width = declaration.width ∧ declaration.dir ≠ some .input := by
      simpa only [equationMatches,lookup] using matched
    have name : assignment.name = declaration.name := matched.1.trans sameName.symm
    have member : Binding.assign assignment ∈ plan.program := by
      apply List.mem_append_right
      exact List.mem_map.mpr ⟨assignment,assignmentMember,rfl⟩
    have value := evaluate_assignment plan.types inputs plan.program (fun _ _ => 0)
      [] plan.ordered assignment member
    change plan.env inputs assignment.width assignment.name =
      assignment.expr.assign plan.types (plan.env inputs) assignment.width at value
    refine ⟨assignment.expr,matched.2.1.symm,?_⟩
    have atDeclarationWidth := Eq.mp (congrArg
      (fun width => assignment.expr.assign plan.types (plan.env inputs) width =
        plan.env inputs width assignment.name) matched.2.2.1) value.symm
    simpa only [name] using atDeclarationWidth

/-- Every accepted plan's final environment automatically agrees with all
primary-input slices of the original input array. -/
theorem inputsAgree {design : Design} (plan : Plan design) (inputs : Array Bool) :
    InputsAgree inputs (plan.env inputs) design.signals.toList 0 := by
  apply inputsAgree_of_inputBindings
  intro name width position member
  exact evaluate_input plan.types inputs plan.program (fun _ _ => 0) [] plan.ordered
    name width position (List.mem_append_left _ member)

theorem combinational {design : Design} (plan : Plan design) : Combinational design := by
  intro equation member
  exact plan.combinational equation (by simpa using member)

/-- Full cold module execution is correct against the automatically evaluated
source environment of its accepted plan. -/
theorem runDesign_correct {design : Design} (plan : Plan design) (options : Synth.Options)
    (inputs states : Array Bool) {after : Context} {circuit : Circuit}
    (run : runDesign (initialContext design options) = .ok (circuit,after)) :
    CorrectCircuit design inputs states (plan.env inputs) circuit :=
  CombinationalModuleProofs.runDesign_correct design options (combinational plan)
    (sourceModel plan inputs) inputs states (inputsAgree plan inputs) run

/-- The detailed public synthesis API uses the accepted source plan directly;
callers supply neither an equation model nor a separate input-agreement proof. -/
theorem synthesizeDetailed_correct {design : Design} (plan : Plan design)
    (options : Synth.Options) (inputs states : Array Bool) {result : Result}
    (run : synthesizeDetailed design options = .ok result) :
    CorrectCircuit design inputs states (plan.env inputs) result.circuit :=
  CombinationalModuleProofs.synthesizeDetailed_correct design options (combinational plan)
    (sourceModel plan inputs) inputs states (inputsAgree plan inputs) run

/-- The circuit-only public synthesis API has the same automatically supplied
independent source semantics. This is conditional on the actual successful call. -/
theorem synthesize_correct {design : Design} (plan : Plan design) (options : Synth.Options)
    (inputs states : Array Bool) {circuit : Circuit}
    (run : synthesize design options = .ok circuit) :
    CorrectCircuit design inputs states (plan.env inputs) circuit :=
  CombinationalModuleProofs.synthesize_correct design options (combinational plan)
    (sourceModel plan inputs) inputs states (inputsAgree plan inputs) run

end LeanEDA.SourcePlanProofs
