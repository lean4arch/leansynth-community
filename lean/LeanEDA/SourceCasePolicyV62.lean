import LeanEDA.Frontend

/-!
The processor entry uses priority cases and ordinary hold semantics in clocked
processes. Combinational full_case hints remain subject to the elaborator's
explicit undefined-zero refinement. No reachability or one-hot premise is added.
This total, fuel-bounded pass removes only selected `Stmt.fullCase` wrappers;
the parser already discards `parallel_case`. It does not itself add defaults or
change expressions, assignment modes, case labels or their order. Functions,
tasks and initial blocks retain their combinational elaboration policy.

This is a structural AST policy, not a proof of the full IEEE language or of
the entire parser/elaborator. The legacy Elaborate entry point is unchanged.
-/
namespace LeanEDA.SourceCasePolicyV62
open LeanEDA.RTL

def policyName : String := "priority-case-comb-fullcase-zero-v1"

def standardPolicyName : String := "standard-rtl-ignore-case-pragmas"

private def mapArray (rewrite : α → Except String (β × Nat)) (values : Array α) :
    Except String (Array β × Nat) := do
  let results ← values.mapM rewrite
  return (results.map Prod.fst,results.foldl (fun count result => count+result.2) 0)

private def mapOption (rewrite : α → Except String (β × Nat)) : Option α →
    Except String (Option β × Nat)
  | none => .ok (none,0)
  | some value => do
    let (result,count) ← rewrite value
    return (some result,count)

/-- Body rewriting retains every label vector in its original position. -/
def mapCaseArms (rewrite : Stmt → Except String (Stmt × Nat)) :
    List (Array Expr × Stmt) → Except String (List (Array Expr × Stmt) × Nat)
  | [] => .ok ([],0)
  | (labels,body)::rest => do
    let (body,count) ← rewrite body
    let (rest,more) ← mapCaseArms rewrite rest
    return ((labels,body)::rest,count+more)

theorem mapCaseArms_labels (rewrite : Stmt → Except String (Stmt × Nat))
    (arms : List (Array Expr × Stmt)) (result : List (Array Expr × Stmt)) (count : Nat)
    (success : mapCaseArms rewrite arms = .ok (result,count)) :
    result.map Prod.fst = arms.map Prod.fst := by
  induction arms generalizing result count with
  | nil =>
    simp [mapCaseArms] at success
    rcases success with ⟨rfl,rfl⟩
    rfl
  | cons arm rest ih =>
    rcases arm with ⟨labels,body⟩
    cases first : rewrite body with
    | error message => simp [mapCaseArms,first,bind,Functor.map,Except.bind,Except.map] at success
    | ok firstResult =>
      rcases firstResult with ⟨newBody,removed⟩
      cases remaining : mapCaseArms rewrite rest with
      | error message => simp [mapCaseArms,first,remaining,bind,Functor.map,Except.bind,Except.map] at success
      | ok restResult =>
        rcases restResult with ⟨newRest,more⟩
        simp [mapCaseArms,first,remaining,bind,Functor.map,Except.bind,Except.map] at success
        rcases success with ⟨rfl,rfl⟩
        simp [ih newRest more remaining]

def rewriteStmt : Nat → Stmt → Except String (Stmt × Nat)
  | 0, _ => .error "case pragma policy traversal fuel exhausted"
  | fuel+1, statement => do
    match statement with
    | .fullCase body =>
      let (body,count) ← rewriteStmt fuel body
      return (body,count+1)
    | .block statements =>
      let (statements,count) ← mapArray (rewriteStmt fuel) statements
      return (.block statements,count)
    | .branch condition yes no =>
      let (yes,a) ← rewriteStmt fuel yes
      let (no,b) ← rewriteStmt fuel no
      return (.branch condition yes no,a+b)
    | .caseOf selector arms default_ =>
      let (arms,count) ← mapCaseArms (rewriteStmt fuel) arms.toList
      let (default_,more) ← mapOption (rewriteStmt fuel) default_
      return (.caseOf selector arms.toArray default_,count+more)
    | .forLoop name start condition step body local_ =>
      let (body,count) ← rewriteStmt fuel body
      return (.forLoop name start condition step body local_,count)
    | .repeat amount body =>
      let (body,count) ← rewriteStmt fuel body
      return (.repeat amount body,count)
    | .assign .. | .call .. | .skip => return (statement,0)

@[simp] theorem rewriteStmt_assign (fuel : Nat) (lhs rhs : Expr) (nonblocking : Bool) :
    rewriteStmt (fuel+1) (.assign lhs rhs nonblocking) =
      .ok (.assign lhs rhs nonblocking,0) := rfl

@[simp] theorem rewriteStmt_fullCase (fuel : Nat) (body : Stmt) :
    rewriteStmt (fuel+1) (.fullCase body) = (do
      let (result,count) ← rewriteStmt fuel body
      pure (result,count+1)) := rfl

theorem rewriteStmt_case_labels (fuel : Nat) (selector newSelector : Expr)
    (arms newArms : Array (Array Expr × Stmt)) (fallback newFallback : Option Stmt)
    (count : Nat)
    (success : rewriteStmt (fuel+1) (.caseOf selector arms fallback) =
      .ok (.caseOf newSelector newArms newFallback,count)) :
    newSelector = selector ∧ newArms.map Prod.fst = arms.map Prod.fst := by
  cases ha : mapCaseArms (rewriteStmt fuel) arms.toList with
  | error message => simp [rewriteStmt,ha,bind,Functor.map,Except.bind,Except.map] at success
  | ok result =>
    rcases result with ⟨bodies,removed⟩
    cases hd : mapOption (rewriteStmt fuel) fallback with
    | error message => simp [rewriteStmt,ha,hd,bind,Functor.map,Except.bind,Except.map] at success
    | ok result =>
      rcases result with ⟨otherwise,more⟩
      simp [rewriteStmt,ha,hd,bind,Functor.map,Except.bind,Except.map] at success
      rcases success with ⟨⟨rfl,rfl,rfl⟩,rfl⟩
      constructor
      · rfl
      · have labels := mapCaseArms_labels (rewriteStmt fuel) arms.toList bodies removed ha
        exact Array.toList_inj.mp (by simpa using labels)

def rewriteItemWith (keepCombinationalHints : Bool) : Nat → Item → Except String (Item × Nat)
  | 0, _ => .error "case pragma policy traversal fuel exhausted"
  | fuel+1, item => do
    match item with
    | .process clock body =>
      if keepCombinationalHints && clock.isNone then return (item,0)
      let (body,count) ← rewriteStmt fuel body
      return (.process clock body,count)
    | .asyncProcess clock reset high body =>
      let (body,count) ← rewriteStmt fuel body
      return (.asyncProcess clock reset high body,count)
    | .initial body =>
      if keepCombinationalHints then return (item,0)
      let (body,count) ← rewriteStmt fuel body
      return (.initial body,count)
    | .func name width signed_ decls body =>
      if keepCombinationalHints then return (item,0)
      let (body,count) ← rewriteStmt fuel body
      return (.func name width signed_ decls body,count)
    | .task name decls body =>
      if keepCombinationalHints then return (item,0)
      let (body,count) ← rewriteStmt fuel body
      return (.task name decls body,count)
    | .genBlock name items =>
      let (items,count) ← mapArray (rewriteItemWith keepCombinationalHints fuel) items
      return (.genBlock name items,count)
    | .genIf condition yes no =>
      let (yes,a) ← mapArray (rewriteItemWith keepCombinationalHints fuel) yes
      let (no,b) ← mapArray (rewriteItemWith keepCombinationalHints fuel) no
      return (.genIf condition yes no,a+b)
    | .genFor name start condition step items =>
      let (items,count) ← mapArray (rewriteItemWith keepCombinationalHints fuel) items
      return (.genFor name start condition step items,count)
    | .decl .. | .assign .. | .param .. | .inst .. => return (item,0)

@[simp] theorem rewriteItem_comb_preserved (fuel : Nat) (body : Stmt) :
    rewriteItemWith true (fuel+1) (.process none body) = .ok (.process none body,0) := rfl

@[simp] theorem rewriteItem_function_preserved (fuel : Nat) (name : String)
    (width : Option (Expr × Expr)) (signed_ : Bool) (decls : Array Decl) (body : Stmt) :
    rewriteItemWith true (fuel+1) (.func name width signed_ decls body) =
      .ok (.func name width signed_ decls body,0) := rfl

theorem rewriteItem_sequential (fuel : Nat) (clock : String) (body : Stmt) :
    rewriteItemWith true (fuel+1) (.process (some clock) body) = (do
      let (result,count) ← rewriteStmt fuel body
      pure (.process (some clock) result,count)) := rfl

private def applyWith (keepCombinationalHints : Bool) (modules : Array RTL.Module)
    (fuel : Nat) : Except String (Array RTL.Module × Nat) :=
  mapArray (fun module => do
    let (items,count) ← mapArray (rewriteItemWith keepCombinationalHints fuel) module.items
    return ({module with items := items},count)) modules

/-- Historical pure standard-case policy. Kept to reproduce the real processor
combinational-latch rejection, not used by the production processor entry. -/
def applyStandardPolicy (modules : Array RTL.Module) (fuel : Nat := 4096) :
    Except String (Array RTL.Module × Nat) := applyWith false modules fuel

/-- Production policy: strip clocked/async hints, retain combinational hints.
Actual zero refinement still requires the caller's explicit `undefZero` option. -/
def applyPolicy (modules : Array RTL.Module) (fuel : Nat := 4096) :
    Except String (Array RTL.Module × Nat) := applyWith true modules fuel

end LeanEDA.SourceCasePolicyV62
