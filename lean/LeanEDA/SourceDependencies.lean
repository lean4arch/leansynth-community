import LeanEDA.SourceSizing

/-! Executable read dependencies of the independent source semantics.
The list is a conservative syntactic dependency set: it keeps duplicates and
includes all MUX branches, even when a particular input selects only one.
Every read in a dynamic index expression is a dependency in its own right. -/
namespace LeanEDA.SourceDependencies
open SourceSizing

mutual
def dependencies (expr : SourceExpr) : List String :=
  match expr with
  | .ident name => [name]
  | .literal _ _ | .unsized _ => []
  | .binary _ a b | .xnor _ a b | .compare _ a b | .shift _ _ a b | .logical _ a b =>
    dependencies a ++ dependencies b
  | .unary _ a | .signed _ a | .cast _ a | .coerce _ _ a | .coerceSized _ _ _ a
  | .reduce _ a => dependencies a
  | .mux condition yes no => dependencies condition ++ dependencies yes ++ dependencies no
  | .concat xs => dependenciesList xs
  | .replicate _ a | .slice a _ _ => dependencies a
  | .indexExpr a index => dependencies a ++ dependencies index
termination_by structural expr

def dependenciesList (xs : List SourceExpr) : List String :=
  match xs with
  | [] => []
  | x :: xs => dependencies x ++ dependenciesList xs
termination_by structural xs
end

theorem dependenciesList_eq_flatMap (xs : List SourceExpr) :
    dependenciesList xs = xs.flatMap dependencies := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [dependenciesList,List.flatMap_cons,ih]

theorem dependenciesList_mem_of_mem {xs : List SourceExpr} {expr : SourceExpr}
    (member : expr ∈ xs) {name : String} (read : name ∈ dependencies expr) :
    name ∈ dependenciesList xs := by
  rw [dependenciesList_eq_flatMap]
  exact List.mem_flatMap.mpr ⟨expr,member,read⟩

/-- Source types depend only on declarations of syntactically read names. -/
theorem ty_congr (a b : TypeEnv) (expr : SourceExpr)
    (agree : ∀ name ∈ dependencies expr, a name = b name) :
    expr.ty a = expr.ty b := by
  cases expr with
  | ident name => exact agree name (by simp [dependencies])
  | literal _ _ | unsized _ | compare _ _ _ | logical _ _ _ | cast _ _
    | coerce _ _ _ | coerceSized _ _ _ _ | reduce _ _ | indexExpr _ _ | slice _ _ _ => rfl
  | binary op left right =>
    have hl := ty_congr a b left (fun n h => agree n (List.mem_append_left _ h))
    have hr := ty_congr a b right (fun n h => agree n (List.mem_append_right _ h))
    simp only [SourceExpr.ty,hl,hr]
  | xnor alternate left right =>
    have hl := ty_congr a b left (fun n h => agree n (List.mem_append_left _ h))
    have hr := ty_congr a b right (fun n h => agree n (List.mem_append_right _ h))
    simp only [SourceExpr.ty,hl,hr]
  | unary op inner =>
    have hi := ty_congr a b inner agree
    cases op <;> simp only [SourceExpr.ty,hi]
  | shift left arithmetic value amount =>
    have hi := ty_congr a b value (fun n h => agree n (List.mem_append_left _ h))
    simp only [SourceExpr.ty,hi]
  | mux condition yes no =>
    have hy := ty_congr a b yes (fun n h =>
      agree n (List.mem_append_left _ (List.mem_append_right _ h)))
    have hn := ty_congr a b no (fun n h => agree n (List.mem_append_right _ h))
    simp only [SourceExpr.ty,hy,hn]
  | signed sign inner =>
    have hi := ty_congr a b inner agree
    simp only [SourceExpr.ty,hi]
  | concat xs =>
    simp only [SourceExpr.ty,SourceExpr.listWidth_eq_sum]
    congr 1
    congr 1
    apply List.map_congr_left
    intro inner member
    have hi := ty_congr a b inner (fun n h =>
      agree n (dependenciesList_mem_of_mem member h))
    simp only [hi]
  | replicate count inner =>
    have hi := ty_congr a b inner agree
    simp only [SourceExpr.ty,hi]
termination_by sizeOf expr
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  all_goals first | omega |
    (have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

/-- Independent source evaluation depends only on the listed reads. Types are
fixed while values vary; widths and contextual signedness are unchanged. -/
theorem eval_congr (types : TypeEnv) (a b : ValueEnv) (expr : SourceExpr)
    (cw : Nat) (cs : Option Bool)
    (agree : ∀ name ∈ dependencies expr, ∀ width, a width name = b width name) :
    expr.eval types a cw cs = expr.eval types b cw cs := by
  cases expr with
  | ident name =>
    simp only [SourceExpr.eval,agree name (by simp [dependencies])]
  | literal width value => rfl
  | unsized value => rfl
  | binary op left right =>
    have hl : ∀ w s, left.eval types a w s = left.eval types b w s := fun w s =>
      eval_congr types a b left w s (fun name member width =>
        agree name (List.mem_append_left _ member) width)
    have hr : ∀ w s, right.eval types a w s = right.eval types b w s := fun w s =>
      eval_congr types a b right w s (fun name member width =>
        agree name (List.mem_append_right _ member) width)
    simp only [SourceExpr.eval,hl,hr]
  | xnor alternate left right =>
    have hl : ∀ w s, left.eval types a w s = left.eval types b w s := fun w s =>
      eval_congr types a b left w s (fun name member width =>
        agree name (List.mem_append_left _ member) width)
    have hr : ∀ w s, right.eval types a w s = right.eval types b w s := fun w s =>
      eval_congr types a b right w s (fun name member width =>
        agree name (List.mem_append_right _ member) width)
    simp only [SourceExpr.eval,hl,hr]
  | unary op inner =>
    have hi : ∀ w s, inner.eval types a w s = inner.eval types b w s := fun w s =>
      eval_congr types a b inner w s agree
    cases op <;> simp only [SourceExpr.eval,hi]
  | compare op left right =>
    have hl : ∀ w s, left.eval types a w s = left.eval types b w s := fun w s =>
      eval_congr types a b left w s (fun name member width =>
        agree name (List.mem_append_left _ member) width)
    have hr : ∀ w s, right.eval types a w s = right.eval types b w s := fun w s =>
      eval_congr types a b right w s (fun name member width =>
        agree name (List.mem_append_right _ member) width)
    simp only [SourceExpr.eval,hl,hr]
  | shift left arithmetic value amount =>
    have hv : ∀ w s, value.eval types a w s = value.eval types b w s := fun w s =>
      eval_congr types a b value w s (fun name member width =>
        agree name (List.mem_append_left _ member) width)
    have hn : ∀ w s, amount.eval types a w s = amount.eval types b w s := fun w s =>
      eval_congr types a b amount w s (fun name member width =>
        agree name (List.mem_append_right _ member) width)
    simp only [SourceExpr.eval,hv,hn]
  | mux condition yes no =>
    have hc : ∀ w s, condition.eval types a w s = condition.eval types b w s := fun w s =>
      eval_congr types a b condition w s (fun name member width =>
        agree name (List.mem_append_left _ (List.mem_append_left _ member)) width)
    have hy : ∀ w s, yes.eval types a w s = yes.eval types b w s := fun w s =>
      eval_congr types a b yes w s (fun name member width =>
        agree name (List.mem_append_left _ (List.mem_append_right _ member)) width)
    have hn : ∀ w s, no.eval types a w s = no.eval types b w s := fun w s =>
      eval_congr types a b no w s (fun name member width =>
        agree name (List.mem_append_right _ member) width)
    simp only [SourceExpr.eval,hc,hy,hn]
  | logical isAnd left right =>
    have hl : ∀ w s, left.eval types a w s = left.eval types b w s := fun w s =>
      eval_congr types a b left w s (fun name member width =>
        agree name (List.mem_append_left _ member) width)
    have hr : ∀ w s, right.eval types a w s = right.eval types b w s := fun w s =>
      eval_congr types a b right w s (fun name member width =>
        agree name (List.mem_append_right _ member) width)
    simp only [SourceExpr.eval,hl,hr]
  | signed requested inner =>
    have hi : ∀ w s, inner.eval types a w s = inner.eval types b w s := fun w s =>
      eval_congr types a b inner w s agree
    simp only [SourceExpr.eval,hi]
  | cast width inner =>
    have hi : ∀ w s, inner.eval types a w s = inner.eval types b w s := fun w s =>
      eval_congr types a b inner w s agree
    simp only [SourceExpr.eval,hi]
  | coerce width sign inner =>
    have hi : ∀ w s, inner.eval types a w s = inner.eval types b w s := fun w s =>
      eval_congr types a b inner w s agree
    simp only [SourceExpr.eval,hi]
  | coerceSized value literalWidth sign inner =>
    have hi : ∀ w s, inner.eval types a w s = inner.eval types b w s := fun w s =>
      eval_congr types a b inner w s agree
    simp only [SourceExpr.eval,hi]
  | reduce op inner =>
    have hi : ∀ w s, inner.eval types a w s = inner.eval types b w s := fun w s =>
      eval_congr types a b inner w s agree
    simp only [SourceExpr.eval,hi]
  | concat xs =>
    have hs : SourceExpr.evalList types a xs = SourceExpr.evalList types b xs := by
      simp only [SourceExpr.evalList_eq_map]
      apply List.map_congr_left
      intro inner member
      have hi := eval_congr types a b inner 0 none (fun name read width =>
        agree name (dependenciesList_mem_of_mem member read) width)
      simp only [hi]
    exact congrArg (fun values : List PackedValue =>
      (concatValues values).2.setWidth ((.concat xs : SourceExpr).width types cw)) hs
  | replicate count inner =>
    have hi : ∀ w s, inner.eval types a w s = inner.eval types b w s := fun w s =>
      eval_congr types a b inner w s agree
    have hp : (⟨inner.width types 0,inner.eval types a 0 none⟩ : PackedValue) =
        ⟨inner.width types 0,inner.eval types b 0 none⟩ :=
      congrArg (fun value => (⟨inner.width types 0,value⟩ : PackedValue)) (hi 0 none)
    exact congrArg (fun x : PackedValue =>
      (if count.eval == 0 then (⟨0,0⟩ : PackedValue)
        else repeatValueFrom x x (count.eval - 1)).2.setWidth
          ((.replicate count inner : SourceExpr).width types cw)) hp
  | indexExpr inner ix =>
    have hi : ∀ w s, inner.eval types a w s = inner.eval types b w s := fun w s =>
      eval_congr types a b inner w s (fun name member width =>
        agree name (List.mem_append_left _ member) width)
    have hx : ∀ w s, ix.eval types a w s = ix.eval types b w s := fun w s =>
      eval_congr types a b ix w s (fun name member width =>
        agree name (List.mem_append_right _ member) width)
    simp only [SourceExpr.eval,hi,hx]
  | slice inner high low =>
    have hi : ∀ w s, inner.eval types a w s = inner.eval types b w s := fun w s =>
      eval_congr types a b inner w s agree
    simp only [SourceExpr.eval,hi]

termination_by sizeOf expr
decreasing_by
  all_goals subst_vars
  all_goals simp_wf
  all_goals first | omega |
    (have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

theorem assign_congr (types : TypeEnv) (a b : ValueEnv) (expr : SourceExpr)
    (target : Nat)
    (agree : ∀ name ∈ dependencies expr, ∀ width, a width name = b width name) :
    expr.assign types a target = expr.assign types b target := by
  unfold SourceExpr.assign
  rw [eval_congr types a b expr target none agree]

end LeanEDA.SourceDependencies
