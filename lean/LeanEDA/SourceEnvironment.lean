import LeanEDA.SourceDependencies
import LeanEDA.InputInitialization

/-! Independent source-environment construction from an ordered program.
The program contains positional primary-input reads and source assignments.
Every write is fresh, and assignment dependencies must have been introduced
earlier. Evaluation uses original input slices and SourceExpr semantics only;
no normalization, synthesized graph or circuit evaluator defines a value. -/
namespace LeanEDA.SourceEnvironment
open SourceSizing InputInitialization SourceDependencies

structure Assignment where
  name : String
  width : Nat
  expr : SourceExpr
  deriving Repr, DecidableEq

inductive Binding where
  | input (name : String) (width offset : Nat)
  | assign (assignment : Assignment)
  deriving Repr, DecidableEq

def Binding.name : Binding → String
  | .input name _ _ => name
  | .assign assignment => assignment.name

def Binding.width : Binding → Nat
  | .input _ width _ => width
  | .assign assignment => assignment.width

def Binding.dependencies : Binding → List String
  | .input _ _ _ => []
  | .assign assignment => SourceDependencies.dependencies assignment.expr

/-- A binding's independent value at its declared width. -/
def Binding.value (binding : Binding) (types : TypeEnv) (inputs : Array Bool)
    (env : ValueEnv) : BitVec binding.width :=
  match binding with
  | .input _ width offset => inputSlice inputs offset width
  | .assign assignment => assignment.expr.assign types env assignment.width

/-- A fixed-width source value is exposed at each requested environment width
by the standard unsigned width conversion. Source expressions subsequently
apply their independently specified signed/contextual conversion rules. -/
def setValue (env : ValueEnv) (name : String) {width : Nat}
    (value : BitVec width) : ValueEnv :=
  fun requested query => if query = name then value.setWidth requested else env requested query

/-- Test the queried name before computing the binding value. The compiler
turns a function-valued environment into a query closure; evaluating the value
before this test would recompute unrelated assignments on every lookup. -/
def step (types : TypeEnv) (inputs : Array Bool) (env : ValueEnv)
    (binding : Binding) : ValueEnv :=
  fun requested query => if query = binding.name then
    (binding.value types inputs env).setWidth requested else env requested query

/-- The query-first implementation has exactly the original source semantics. -/
theorem step_eq_setValue (types : TypeEnv) (inputs : Array Bool) (env : ValueEnv)
    (binding : Binding) :
    step types inputs env binding = setValue env binding.name (binding.value types inputs env) := rfl

/-- Total left-to-right source evaluation; the initial environment is explicit. -/
def evaluate (types : TypeEnv) (inputs : Array Bool) : List Binding → ValueEnv → ValueEnv
  | [], env => env
  | binding :: rest, env => evaluate types inputs rest (step types inputs env binding)

/-- A fresh write may only read already available names. This condition is
independent of input values and can be checked once for every assignment. -/
def Ordered (available : List String) : List Binding → Prop
  | [] => True
  | binding :: rest =>
    binding.name ∉ available ∧
    (∀ name ∈ binding.dependencies, name ∈ available) ∧
    Ordered (binding.name :: available) rest

instance instDecidableOrdered (available : List String) :
    (program : List Binding) → Decidable (Ordered available program)
  | [] => isTrue trivial
  | binding :: rest =>
    letI := instDecidableOrdered (binding.name :: available) rest
    inferInstanceAs (Decidable (binding.name ∉ available ∧
      (∀ name ∈ binding.dependencies, name ∈ available) ∧
      Ordered (binding.name :: available) rest))

@[simp] theorem setValue_self (env : ValueEnv) (name : String) {width : Nat}
    (value : BitVec width) (requested : Nat) :
    setValue env name value requested name = value.setWidth requested := by
  simp [setValue]

@[simp] theorem setValue_self_width (env : ValueEnv) (name : String) {width : Nat}
    (value : BitVec width) : setValue env name value width name = value := by
  simp [setValue]

theorem setValue_other (env : ValueEnv) (name query : String) {width : Nat}
    (value : BitVec width) (requested : Nat) (different : query ≠ name) :
    setValue env name value requested query = env requested query := by
  simp [setValue,different]

/-- Dependency agreement is sufficient for the value of either binding kind. -/
theorem Binding.value_congr (binding : Binding) (types : TypeEnv) (inputs : Array Bool)
    (before after : ValueEnv)
    (agree : ∀ name ∈ binding.dependencies, ∀ width,
      before width name = after width name) :
    binding.value types inputs before = binding.value types inputs after := by
  cases binding with
  | input name width offset => rfl
  | assign assignment =>
    exact assign_congr types before after assignment.expr assignment.width agree

/-- An ordered program never overwrites any previously available value, at
any environment width. No semantic fact about the initial values is assumed. -/
theorem evaluate_preserves (types : TypeEnv) (inputs : Array Bool)
    (program : List Binding) (initial : ValueEnv) (available : List String)
    (ordered : Ordered available program) (name : String) (member : name ∈ available)
    (width : Nat) :
    evaluate types inputs program initial width name = initial width name := by
  induction program generalizing initial available with
  | nil => rfl
  | cons binding rest ih =>
    have different : name ≠ binding.name := fun same => ordered.1 (same ▸ member)
    rw [evaluate,ih (step types inputs initial binding) (binding.name :: available)
      ordered.2.2 (List.mem_cons_of_mem _ member)]
    exact setValue_other initial binding.name name (binding.value types inputs initial)
      width different

/-- Every binding satisfies its own source equation in the final environment.
Later writes preserve the already available dependencies and the fresh result. -/
theorem evaluate_binding (types : TypeEnv) (inputs : Array Bool)
    (program : List Binding) (initial : ValueEnv) (available : List String)
    (ordered : Ordered available program) (binding : Binding) (member : binding ∈ program) :
    evaluate types inputs program initial binding.width binding.name =
      binding.value types inputs (evaluate types inputs program initial) := by
  induction program generalizing initial available with
  | nil => simp at member
  | cons head rest ih =>
    rcases List.mem_cons.mp member with same | member
    · subst binding
      have result : evaluate types inputs (head :: rest) initial head.width head.name =
          head.value types inputs initial := by
        rw [evaluate,evaluate_preserves types inputs rest (step types inputs initial head)
          (head.name :: available) ordered.2.2 head.name (by simp)]
        exact setValue_self_width initial head.name (head.value types inputs initial)
      have sameReads : ∀ name ∈ head.dependencies, ∀ width,
          evaluate types inputs (head :: rest) initial width name = initial width name := by
        intro name dependency width
        exact evaluate_preserves types inputs (head :: rest) initial available ordered name
          (ordered.2.1 name dependency) width
      exact result.trans (head.value_congr types inputs
        (evaluate types inputs (head :: rest) initial) initial sameReads).symm
    · exact ih (step types inputs initial head) (head.name :: available) ordered.2.2 member

theorem evaluate_input (types : TypeEnv) (inputs : Array Bool)
    (program : List Binding) (initial : ValueEnv) (available : List String)
    (ordered : Ordered available program) (name : String) (width offset : Nat)
    (member : Binding.input name width offset ∈ program) :
    evaluate types inputs program initial width name = inputSlice inputs offset width :=
  evaluate_binding types inputs program initial available ordered (.input name width offset) member

theorem evaluate_assignment (types : TypeEnv) (inputs : Array Bool)
    (program : List Binding) (initial : ValueEnv) (available : List String)
    (ordered : Ordered available program) (assignment : Assignment)
    (member : Binding.assign assignment ∈ program) :
    evaluate types inputs program initial assignment.width assignment.name =
      assignment.expr.assign types (evaluate types inputs program initial) assignment.width :=
  evaluate_binding types inputs program initial available ordered (.assign assignment) member

end LeanEDA.SourceEnvironment
