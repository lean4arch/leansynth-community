import LeanEDA.SourceEnvironment

/-! Executable source plans for finite acyclic combinational designs.
The scheduler proposes an order. A separate finite checker returns that order
with proofs of original-equation coverage, fresh writes and available reads.
Values are subsequently computed only by the independent source evaluator. -/
namespace LeanEDA.SourcePlan
open Elab SourceSizing SourceEnvironment

deriving instance DecidableEq for RTL.Dir

def declarationTypes (design : Design) : TypeEnv := fun name =>
  match (Synth.declarationMap design)[name]? with
  | some declaration => ⟨declaration.width, declaration.signed⟩
  | none => ⟨0, false⟩

def inputBindings : List Signal → Nat → List Binding
  | [], _ => []
  | signal :: rest, offset =>
    if signal.dir == some .input then
      .input signal.name signal.width offset :: inputBindings rest (offset + signal.width)
    else inputBindings rest offset

def equationMatches (design : Design) (equation : Equation)
    (assignment : Assignment) : Prop :=
  assignment.name = equation.name ∧ assignment.expr.rtl = equation.rhs ∧
    match (Synth.declarationMap design)[equation.name]? with
    | none => False
    | some declaration => assignment.width = declaration.width ∧ declaration.dir ≠ some .input

instance (design : Design) (equation : Equation) (assignment : Assignment) :
    Decidable (equationMatches design equation assignment) := by
  unfold equationMatches
  cases (Synth.declarationMap design)[equation.name]? <;> infer_instance

def EquationsMatch (design : Design) (assignments : List Assignment) : Prop :=
  (∀ equation ∈ design.equations.toList,
    ∃ assignment ∈ assignments, equationMatches design equation assignment) ∧
  (∀ assignment ∈ assignments,
    ∃ equation ∈ design.equations.toList, equationMatches design equation assignment)

instance (design : Design) (assignments : List Assignment) :
    Decidable (EquationsMatch design assignments) := by
  unfold EquationsMatch
  infer_instance

structure Plan (design : Design) where
  assignments : List Assignment
  declarationsUnique : (design.signals.toList.map Signal.name).Nodup
  equationsUnique : (design.equations.toList.map Equation.name).Nodup
  combinational : ∀ equation ∈ design.equations.toList, equation.clock = none
  «matches» : EquationsMatch design assignments
  ordered : Ordered []
    (inputBindings design.signals.toList 0 ++ assignments.map Binding.assign)
  outputsAvailable : ∀ signal ∈ design.signals.toList, signal.dir = some .output →
    signal.name ∈
      (inputBindings design.signals.toList 0 ++ assignments.map Binding.assign).map Binding.name

def Plan.program {design : Design} (plan : Plan design) : List Binding :=
  inputBindings design.signals.toList 0 ++ plan.assignments.map Binding.assign

def Plan.types {design : Design} (_plan : Plan design) : TypeEnv := declarationTypes design

def Plan.env {design : Design} (plan : Plan design) (inputs : Array Bool) : ValueEnv :=
  evaluate plan.types inputs plan.program (fun _ _ => 0)

/-- Runtime limits apply to every node, including values hidden by later casts.
The literal operands of coercion, replication and selection are bounded before their
numeric interpretation, so an enormous explicit constant width is rejected. -/
def constantWidthOK (constant : SourceConst) : Bool :=
  0 < constant.ty.width && constant.ty.width ≤ 4096

mutual
def sourceWidthsOK (types : TypeEnv) (expr : SourceExpr) : Bool :=
  let children := match expr with
    | .ident _ | .literal _ _ | .unsized _ => true
    | .binary _ a b | .xnor _ a b | .compare _ a b | .shift _ _ a b | .logical _ a b =>
      sourceWidthsOK types a && sourceWidthsOK types b
    | .unary _ a | .signed _ a | .cast _ a | .coerce _ _ a | .reduce _ a =>
      sourceWidthsOK types a
    | .coerceSized value literalWidth _ a =>
      constantWidthOK ⟨value, some literalWidth⟩ && sourceWidthsOK types a
    | .mux condition yes no => sourceWidthsOK types condition &&
      sourceWidthsOK types yes && sourceWidthsOK types no
    | .concat xs => sourceListWidthsOK types xs
    | .replicate count a => constantWidthOK count && sourceWidthsOK types a
    | .indexExpr a ix => sourceWidthsOK types ix && sourceWidthsOK types a
    | .slice a high low => constantWidthOK high && constantWidthOK low && sourceWidthsOK types a
  children && (0 < (expr.ty types).width && (expr.ty types).width ≤ 4096)
termination_by structural expr

def sourceListWidthsOK (types : TypeEnv) (xs : List SourceExpr) : Bool :=
  match xs with
  | [] => true
  | x :: rest => sourceWidthsOK types x && sourceListWidthsOK types rest
termination_by structural xs
end

def ready (available : List String) (assignment : Assignment) : Bool :=
  (SourceDependencies.dependencies assignment.expr).all available.contains

/-- Stable first-ready selection preserves the relative order of other items. -/
def selectReady (available : List String) : List Assignment → Option (Assignment × List Assignment)
  | [] => none
  | assignment :: rest =>
    if ready available assignment then some (assignment, rest)
    else do
      let (next, remaining) ← selectReady available rest
      return (next, assignment :: remaining)

/-- Fuel is the original equation count. The checker below independently
certifies the result, without assuming that this scheduler is correct. -/
def schedule : Nat → List String → List Assignment → Except String (List Assignment)
  | _, _, [] => .ok []
  | 0, _, _ :: _ => .error "source-plan: cycle (scheduling fuel exhausted)"
  | fuel + 1, available, pending@(_ :: _) => do
    let some (assignment, rest) := selectReady available pending
      | throw "source-plan: cycle (no equation has all dependencies available)"
    let ordered ← schedule fuel (assignment.name :: available) rest
    return assignment :: ordered

def topologicalOrder (available : List String) (assignments : List Assignment) :
    Except String (List Assignment) := schedule assignments.length available assignments

def validateHeader (design : Design) : Except String Unit := do
  if design.signals.size > 4096 then
    throw "source-plan: limit (more than 4096 declarations)"
  if design.equations.size > 4096 then
    throw "source-plan: limit (more than 4096 equations)"
  if ¬ (design.signals.toList.map Signal.name).Nodup then
    throw "source-plan: duplicate declarations"
  if ¬ (design.equations.toList.map Equation.name).Nodup then
    throw "source-plan: duplicate equations"
  for signal in design.signals do
    if signal.width == 0 || signal.width > 4096 then
      throw s!"source-plan: declaration width outside 1..4096: {signal.name}"
  for equation in design.equations do
    if equation.clock.isSome then
      throw s!"source-plan: clocked equation: {equation.name}"
    if equation.asyncReset.isSome then
      throw s!"source-plan: asynchronous reset metadata: {equation.name}"

def decodeEquation (design : Design) (equation : Equation) : Except String Assignment := do
  let some declaration := (Synth.declarationMap design)[equation.name]?
    | throw s!"source-plan: undeclared driver: {equation.name}"
  if declaration.dir == some .input then
    throw s!"source-plan: input driver: {equation.name}"
  let some expr := SourceExpr.ofRTL equation.rhs
    | throw s!"source-plan: unsupported source expression: {equation.name}"
  if expr.rtl = equation.rhs then
    return ⟨equation.name, declaration.width, expr⟩
  else throw s!"source-plan: source roundtrip mismatch: {equation.name}"

def availableNames (design : Design) (assignments : List Assignment) : List String :=
  (inputBindings design.signals.toList 0).map Binding.name ++ assignments.map Assignment.name

def validateReads (design : Design) (assignments : List Assignment) : Except String Unit := do
  let declarations := Synth.declarationMap design
  let available := availableNames design assignments
  for assignment in assignments do
    for name in SourceDependencies.dependencies assignment.expr do
      if declarations[name]?.isNone then
        throw s!"source-plan: undeclared dependency: {assignment.name} reads {name}"
      if !available.contains name then
        throw s!"source-plan: undriven dependency: {assignment.name} reads {name}"

def validateWidths (design : Design) (assignments : List Assignment) : Except String Unit := do
  if assignments.length > 4096 then
    throw "source-plan: limit (more than 4096 assignments)"
  for assignment in assignments do
    if assignment.width == 0 || assignment.width > 4096 then
      throw s!"source-plan: assignment width outside 1..4096: {assignment.name}"
    if !sourceWidthsOK (declarationTypes design) assignment.expr then
      throw s!"source-plan: source width outside 1..4096: {assignment.name}"

def validateOutputs (design : Design) (assignments : List Assignment) : Except String Unit := do
  let available := availableNames design assignments
  for signal in design.signals do
    if signal.dir == some .output && !available.contains signal.name then
      throw s!"source-plan: undriven output: {signal.name}"

/-- All semantic certificates arise from finite decidable checks against the
original design, even if a caller supplies an arbitrary candidate schedule. -/
def certify (design : Design) (assignments : List Assignment) : Except String (Plan design) :=
  if hd : (design.signals.toList.map Signal.name).Nodup then
    if he : (design.equations.toList.map Equation.name).Nodup then
      if hc : ∀ equation ∈ design.equations.toList, equation.clock = none then
        if hm : EquationsMatch design assignments then
          if ho : Ordered [] (inputBindings design.signals.toList 0 ++
              assignments.map Binding.assign) then
            if hout : ∀ signal ∈ design.signals.toList, signal.dir = some .output →
                signal.name ∈ (inputBindings design.signals.toList 0 ++
                  assignments.map Binding.assign).map Binding.name then
              .ok ⟨assignments, hd, he, hc, hm, ho, hout⟩
            else .error "source-plan: undriven output (certificate)"
          else .error "source-plan: invalid dependency order"
        else .error "source-plan: equations do not match candidate assignments"
      else .error "source-plan: clocked equation (certificate)"
    else .error "source-plan: duplicate equations"
  else .error "source-plan: duplicate declarations"

/-- Public candidate checker, including the same finite runtime limits as the
automatic planner. A successful result always carries the `Plan` proofs. -/
def check (design : Design) (assignments : List Assignment) : Except String (Plan design) := do
  validateHeader design
  validateReads design assignments
  validateWidths design assignments
  validateOutputs design assignments
  certify design assignments

/-- Decode all original equations, reject dangling reads, topologically order
the entire equation set, then certify that exact schedule against the design. -/
def prepare (design : Design) : Except String (Plan design) := do
  validateHeader design
  let assignments ← design.equations.toList.mapM (decodeEquation design)
  validateReads design assignments
  validateWidths design assignments
  let ordered ← topologicalOrder ((inputBindings design.signals.toList 0).map Binding.name) assignments
  check design ordered

/-- Certification returns the very candidate that was checked. -/
theorem certify_assignments (design : Design) (assignments : List Assignment)
    (plan : Plan design) (accepted : certify design assignments = .ok plan) :
    plan.assignments = assignments := by
  unfold certify at accepted
  repeat' split at accepted
  all_goals cases accepted <;> rfl

theorem check_assignments (design : Design) (assignments : List Assignment)
    (plan : Plan design) (accepted : check design assignments = .ok plan) :
    plan.assignments = assignments := by
  unfold check at accepted
  cases header : validateHeader design with
  | error error => simp [header, bind, Except.bind] at accepted
  | ok header =>
    cases reads : validateReads design assignments with
    | error error => simp [header, reads, bind, Except.bind] at accepted
    | ok reads =>
      cases widths : validateWidths design assignments with
      | error error => simp [header, reads, widths, bind, Except.bind] at accepted
      | ok widths =>
        cases outputs : validateOutputs design assignments with
        | error error => simp [header, reads, widths, outputs, bind, Except.bind] at accepted
        | ok outputs =>
          simp only [header, reads, widths, outputs, Except.bind, pure, bind] at accepted
          exact certify_assignments design assignments plan accepted

end LeanEDA.SourcePlan
