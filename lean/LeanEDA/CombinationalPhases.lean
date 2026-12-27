import LeanEDA.InitializationComposition

/-! Success decomposition of the actual production module pipeline.
Combinational designs skip both state phases by a proved identity. The final
checker and returned circuit remain the real production operations. -/
namespace LeanEDA.CombinationalPhases
open Backend Synth Elab LoweringCacheProofs LoweringProofs

/-- The original equation array contains no clocked equation. -/
def Combinational (design : Design) : Prop :=
  ∀ equation ∈ design.equations, equation.clock = none

theorem allocateStates_combinational (equations : List Equation)
    (combinational : ∀ equation ∈ equations, equation.clock = none) :
    allocateStates equations = pure () := by
  induction equations with
  | nil => rfl
  | cons equation rest ih =>
    have clock := combinational equation (by simp)
    have tail := ih (fun eq h => combinational eq (List.mem_cons_of_mem _ h))
    funext ctx
    simp only [allocateStates, clock, Option.isSome_none, Bool.false_eq_true,
      if_false, state_bind_run, state_pure_run, tail]

theorem compileStates_combinational (equations : List Equation)
    (combinational : ∀ equation ∈ equations, equation.clock = none)
    (clock : Option Wire) : compileStates equations clock = pure clock := by
  induction equations generalizing clock with
  | nil => rfl
  | cons equation rest ih =>
    have noClock := combinational equation (by simp)
    have tail := ih (fun eq h => combinational eq (List.mem_cons_of_mem _ h)) clock
    funext ctx
    simp only [compileStates, noClock, state_bind_run, state_pure_run, tail]

/-- Actual successful extraction returns the current circuit unchanged, and
the actual Backend.check invocation has succeeded on that exact object. -/
theorem finishCircuit_success {before after : Context} {circuit : Circuit}
    (run : finishCircuit before = .ok (circuit,after)) :
    circuit = before.builder.circuit ∧ after = before ∧
      Backend.check circuit = .ok () := by
  simp only [finishCircuit, state_bind_run, state_get_run] at run
  cases checked : Backend.check before.builder.circuit with
  | error message =>
    simp only [checked, fromExcept, state_throw_run] at run
    contradiction
  | ok token =>
    cases token
    simp only [checked, fromExcept, state_pure_run] at run
    cases run
    exact ⟨rfl,rfl,checked⟩

/-- Removing the two state phases is a theorem about the actual runDesign;
the output, all-equation and checker phases are still executed. -/
theorem runDesign_combinational (before : Context)
    (combinational : Combinational before.design) :
    runDesign before = (do
      initializeDesign
      resolveOutputs before.design.signals.toList
      validateEquations before.design.equations.toList
      finishCircuit) before := by
  have clocks : ∀ equation ∈ before.design.equations.toList, equation.clock = none :=
    fun equation member => combinational equation (by simpa using member)
  simp only [runDesign, state_bind_run, state_get_run,
    allocateStates_combinational _ clocks, compileStates_combinational _ clocks,
    state_pure_run]

/-- Exact success witnesses for all production combinational phases. -/
theorem runDesign_combinational_success {before after : Context} {circuit : Circuit}
    (combinational : Combinational before.design)
    (run : runDesign before = .ok (circuit,after)) :
    ∃ initialized published,
      initializeDesign before = .ok ((),initialized) ∧
      resolveOutputs before.design.signals.toList initialized = .ok ((),published) ∧
      validateEquations before.design.equations.toList published = .ok ((),after) ∧
      circuit = after.builder.circuit ∧ Backend.check circuit = .ok () := by
  rw [runDesign_combinational before combinational] at run
  obtain ⟨token,initialized,initRun,rest⟩ := bind_success initializeDesign _ run
  cases token
  obtain ⟨token,published,outputRun,rest⟩ :=
    bind_success (resolveOutputs before.design.signals.toList) _ rest
  cases token
  obtain ⟨token,checked,equationRun,finishRun⟩ :=
    bind_success (validateEquations before.design.equations.toList) _ rest
  cases token
  obtain ⟨circuitEq,afterEq,check⟩ := finishCircuit_success finishRun
  subst after
  exact ⟨initialized,published,initRun,outputRun,equationRun,circuitEq,check⟩

/-- The detailed entry may normalize additional reporting roots after running
the module, but its returned Circuit is exactly the earlier runDesign result. -/
theorem synthesizeDetailed_runDesign (design : Design) (options : Synth.Options)
    {result : Result} (run : synthesizeDetailed design options = .ok result) :
    ∃ after, runDesign (initialContext design options) = .ok (result.circuit,after) := by
  unfold synthesizeDetailed at run
  cases actionRun : (do
      let c ← runDesign
      let mut roots := #[]
      for equation in design.equations do
        let signal ← decl equation.name
        roots := roots.push (equation.name,← normalize equation.rhs signal.width)
      return (c,roots) : S (Circuit × Array (String × WordIR.Word)))
      (initialContext design options) with
  | error message => simp only [actionRun, Except.bind] at run; contradiction
  | ok pair =>
    rcases pair with ⟨⟨circuit,roots⟩,final⟩
    simp only [actionRun, Except.bind, Except.pure] at run
    cases run
    obtain ⟨c,after,moduleRun,rest⟩ := bind_success runDesign _ actionRun
    simp only [state_bind_run] at rest
    split at rest
    · contradiction
    · rename_i value next _
      change Except.ok ((c,value),next) = Except.ok ((circuit,roots),final) at rest
      cases rest
      exact ⟨after,moduleRun⟩

theorem synthesize_runDesign (design : Design) (options : Synth.Options)
    {circuit : Circuit} (run : synthesize design options = .ok circuit) :
    ∃ after, runDesign (initialContext design options) = .ok (circuit,after) := by
  unfold synthesize at run
  cases detailed : synthesizeDetailed design options with
  | error message => simp only [detailed, Except.bind] at run; contradiction
  | ok result =>
    simp only [detailed, Except.bind, Except.pure] at run
    cases run
    exact synthesizeDetailed_runDesign design options detailed

end LeanEDA.CombinationalPhases
