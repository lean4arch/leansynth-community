import LeanEDA.SourcePlan
import LeanEDA.StateInitialization
import LeanEDA.SequentialSemantics

/-! Independent source planning for synchronous state machines. Current-state
bindings cut feedback before combinational scheduling. Every clocked RHS is
evaluated against the same completed old-state environment; no clocked result
is published back into that environment during a transition. -/
namespace LeanEDA.SequentialSource
open Elab SourceSizing SourceEnvironment StateInitialization

def currentSignals (design : Design) : List Signal :=
  stateSignals (Synth.declarationMap design) design.equations.toList

def stateBindings : List Signal → Nat → List Binding
  | [], _ => []
  | signal :: rest, offset =>
    .input signal.name signal.width offset :: stateBindings rest (offset+signal.width)

def stateProgram (design : Design) : List Binding := stateBindings (currentSignals design) 0

def combinationalDesign (design : Design) : Design :=
  {design with equations := design.equations.filter (fun equation => equation.clock.isNone)}

def currentProgram (design : Design) (assignments : List Assignment) : List Binding :=
  SourcePlan.inputBindings design.signals.toList 0 ++ assignments.map Binding.assign

def ClockedMatches (design : Design) (expressions : Std.HashMap String SourceExpr) : Prop :=
  ∀ equation ∈ design.equations.toList, equation.clock.isSome = true →
    match expressions[equation.name]? with
    | none => False
    | some expr => expr.rtl = equation.rhs

instance (design : Design) (expressions : Std.HashMap String SourceExpr) :
    Decidable (ClockedMatches design expressions) := by
  letI : DecidablePred (fun equation : Equation => equation.clock.isSome = true →
      match expressions[equation.name]? with
      | none => False
      | some expr => expr.rtl = equation.rhs) := fun equation => by
    dsimp only
    cases expressions[equation.name]? <;> infer_instance
  unfold ClockedMatches
  infer_instance

structure Plan (design : Design) where
  assignments : List Assignment
  nextExpressions : Std.HashMap String SourceExpr
  declarationsUnique : (design.signals.toList.map Signal.name).Nodup
  equationsUnique : (design.equations.toList.map Equation.name).Nodup
  combinationalMatches : SourcePlan.EquationsMatch (combinationalDesign design) assignments
  clockedMatches : ClockedMatches design nextExpressions
  stateOrdered : Ordered [] (stateProgram design)
  ordered : Ordered ((stateProgram design).map Binding.name) (currentProgram design assignments)
  outputsAvailable : ∀ signal ∈ design.signals.toList, signal.dir = some .output →
    signal.name ∈ (stateProgram design ++ currentProgram design assignments).map Binding.name

def Plan.types {design : Design} (_plan : Plan design) : TypeEnv :=
  SourcePlan.declarationTypes design

def Plan.stateEnv {design : Design} (plan : Plan design) (states : Array Bool) : ValueEnv :=
  SourceEnvironment.evaluate plan.types states (stateProgram design) (fun _ _ => 0)

def Plan.env {design : Design} (plan : Plan design) (inputs states : Array Bool) : ValueEnv :=
  SourceEnvironment.evaluate plan.types inputs (currentProgram design plan.assignments)
    (plan.stateEnv states)

/-- All next-state RHSs read one immutable current environment. A query at a
different width uses the source expression's contextual assignment semantics. -/
def Plan.next {design : Design} (plan : Plan design) (inputs states : Array Bool) : ValueEnv :=
  fun width name => match plan.nextExpressions[name]? with
    | none => 0
    | some expr => expr.assign plan.types (plan.env inputs states) width

def Plan.outputs {design : Design} (plan : Plan design) (inputs states : Array Bool) :
    List (String × Nat × Nat) :=
  (design.signals.toList.filter (fun signal => signal.dir == some .output)).map
    (fun signal => (signal.name,signal.width,(plan.env inputs states signal.width signal.name).toNat))

/-- One simultaneous abstract positive-edge update, including active asynchronous
reset selection. All data expressions are evaluated before any state is replaced. -/
def Plan.step {design : Design} (plan : Plan design) (inputs states : Array Bool) : Array Bool :=
  SequentialSemantics.sourceNext plan.types (Synth.declarationMap design)
    design.equations.toList (plan.env inputs states) (plan.next inputs states)

/-- Declared initial constants constrain their bits; every other bit comes
from an explicit user-supplied choice of the unspecified initial state. -/
def Plan.initial {design : Design} (plan : Plan design) (seed : Array Bool) : Array Bool :=
  ((SequentialSemantics.stateBits plan.types (Synth.declarationMap design) design.equations.toList).mapIdx
    (fun index spec => match spec.initial with
      | some value => (BitVec.ofNat spec.width value).getLsbD spec.bit
      | none => seed[index]?.getD false)).toArray

/-- State at each abstract edge index. The initial state is supplied explicitly. -/
def Plan.trace {design : Design} (plan : Plan design) (initial : Array Bool)
    (inputs : Nat → Array Bool) : Nat → Array Bool
  | 0 => initial
  | time+1 => plan.step (inputs time) (plan.trace initial inputs time)

def availableNames (design : Design) (assignments : List Assignment) : List String :=
  (stateProgram design ++ currentProgram design assignments).map Binding.name

def validateHeader (design : Design) : Except String Unit := do
  SourcePlan.validateHeader (combinationalDesign design)
  if design.equations.size > 4096 then throw "sequential-source: more than 4096 equations"
  if ¬ (design.equations.toList.map Equation.name).Nodup then
    throw "sequential-source: duplicate equations"
  let mut commonClock : Option String := none
  let declarations := Synth.declarationMap design
  for equation in design.equations do
    if let some clock := equation.clock then
      let some declaration := declarations[clock]?
        | throw s!"sequential-source: undeclared clock {clock}"
      unless declaration.dir == some .input && declaration.width == 1 do
        throw "sequential-source: clock must be a one-bit primary input"
      if let some previous := commonClock then
        unless previous == clock do throw "sequential-source: multiple clock domains"
      commonClock := some clock
      if let some (reset,_,_) := equation.asyncReset then
        let some declaration := declarations[reset]?
          | throw s!"sequential-source: undeclared asynchronous reset {reset}"
        unless declaration.dir == some .input && declaration.width == 1 do
          throw "sequential-source: asynchronous reset must be a one-bit primary input"
    else if equation.asyncReset.isSome then
      throw "sequential-source: asynchronous reset on an unclocked equation"
  for declaration in design.signals do
    if declaration.init.isSome then
      unless (currentSignals design).any (fun state => state.name == declaration.name) do
        throw s!"sequential-source: initial value on non-state declaration {declaration.name}"

def validateReads (design : Design) (assignments clocked : List Assignment) : Except String Unit := do
  let declarations := Synth.declarationMap design
  let available := availableNames design assignments
  for assignment in assignments ++ clocked do
    for name in SourceDependencies.dependencies assignment.expr do
      if declarations[name]?.isNone then
        throw s!"sequential-source: undeclared dependency {assignment.name} reads {name}"
      if !available.contains name then
        throw s!"sequential-source: undriven dependency {assignment.name} reads {name}"

def certify (design : Design) (assignments : List Assignment)
    (expressions : Std.HashMap String SourceExpr) : Except String (Plan design) :=
  if hd : (design.signals.toList.map Signal.name).Nodup then
    if he : (design.equations.toList.map Equation.name).Nodup then
      if hc : SourcePlan.EquationsMatch (combinationalDesign design) assignments then
        if hn : ClockedMatches design expressions then
          if hs : Ordered [] (stateProgram design) then
            if ho : Ordered ((stateProgram design).map Binding.name) (currentProgram design assignments) then
              if hp : ∀ signal ∈ design.signals.toList, signal.dir = some .output →
                  signal.name ∈ (stateProgram design ++ currentProgram design assignments).map Binding.name then
                .ok ⟨assignments,expressions,hd,he,hc,hn,hs,ho,hp⟩
              else .error "sequential-source: unavailable output"
            else .error "sequential-source: invalid current-value dependency order"
          else .error "sequential-source: invalid state bindings"
        else .error "sequential-source: next-state expressions do not match source"
      else .error "sequential-source: combinational expressions do not match source"
    else .error "sequential-source: duplicate equations"
  else .error "sequential-source: duplicate declarations"

def prepare (design : Design) : Except String (Plan design) := do
  validateHeader design
  let assignments ← (combinationalDesign design).equations.toList.mapM (SourcePlan.decodeEquation design)
  let clocked ← (design.equations.toList.filter (fun equation => equation.clock.isSome)).mapM
    (SourcePlan.decodeEquation design)
  validateReads design assignments clocked
  SourcePlan.validateWidths design (assignments ++ clocked)
  let available := (stateProgram design).map Binding.name ++
    (SourcePlan.inputBindings design.signals.toList 0).map Binding.name
  let ordered ← SourcePlan.topologicalOrder available assignments
  let expressions := clocked.foldl (fun table assignment => table.insert assignment.name assignment.expr)
    ({} : Std.HashMap String SourceExpr)
  certify design ordered expressions

end LeanEDA.SequentialSource
