import LeanEDA.DagProofs
import Init.Data.Array.Monadic

/-! The production linear evaluator satisfies the same node equations as the
    emitter correctness theorems. The `forIn` loop is related to a list fold by
    proof, rather than replaced by a separately assumed evaluator. -/
namespace LeanEDA.DagProofs
open Backend
abbrev EvalState := MProd Nat (MProd Nat (Array Bool))

def evalStep (inputs states : Array Bool) (st : EvalState) : Node → EvalState
  | .const b => ⟨st.1,st.2.1,st.2.2.push b⟩
  | .input _ _ => ⟨st.1+1,st.2.1,st.2.2.push (inputs[st.1]?.getD false)⟩
  | .state _ _ => ⟨st.1,st.2.1+1,st.2.2.push (states[st.2.1]?.getD false)⟩
  | .nand a b => ⟨st.1,st.2.1,st.2.2.push (!(st.2.2[a]?.getD false && st.2.2[b]?.getD false))⟩

theorem evaluate_eq_forIn (c : Circuit) (inputs states : Array Bool) :
    evaluate c inputs states =
      ((forIn (m := Id) c.nodes ⟨0,0,#[]⟩ (fun node st => .yield (evalStep inputs states st node))) : EvalState).2.2 := by
  unfold evaluate
  change (forIn (m := Id) c.nodes ⟨0,0,#[]⟩ _ : EvalState).2.2 = _
  congr 3
  funext node st
  rcases st with ⟨ip,sp,vs⟩
  cases node <;> rfl

theorem evaluate_eq_fold (c : Circuit) (inputs states : Array Bool) :
    evaluate c inputs states = (c.nodes.toList.foldl (evalStep inputs states) ⟨0,0,#[]⟩).2.2 := by
  rw [evaluate_eq_forIn, Array.forIn_yield_eq_foldl, ← Array.foldl_toList]
def arrayValues (values : Array Bool) : Wire → Bool := fun i => values[i]?.getD false

theorem evalStep_size (inputs states : Array Bool) (st : EvalState) (n : Node) :
    (evalStep inputs states st n).2.2.size = st.2.2.size+1 := by
  cases n <;> simp [evalStep]

theorem evalStep_keeps (inputs states : Array Bool) (st : EvalState) (n : Node)
    (i : Nat) (hi : i < st.2.2.size) :
    arrayValues (evalStep inputs states st n).2.2 i = arrayValues st.2.2 i := by
  cases n <;> simp [evalStep, arrayValues, Array.getElem?_push, Nat.ne_of_lt hi]

theorem holds_congr (n : Node) {limit i : Nat} {v₁ v₂ : Wire → Bool}
    (hn : NodeBelow limit n) (hi : i < limit)
    (agree : ∀ j, j < limit → v₁ j = v₂ j) (h : NodeHolds v₂ i n) : NodeHolds v₁ i n := by
  cases n with
  | const b => simpa only [NodeHolds, agree i hi] using h
  | input => trivial
  | state => trivial
  | nand a b =>
    simpa only [NodeHolds, agree i hi, agree a hn.1, agree b hn.2] using h

theorem topological_push {nodes : Array Node} {node : Node}
    (ht : Topological nodes) (hn : NodeBelow nodes.size node) : Topological (nodes.push node) := by
  intro i a b hi
  rw [Array.getElem?_push] at hi
  split at hi
  · next heq =>
    have he : node = Node.nand a b := Option.some.inj hi
    subst node
    simpa [NodeBelow, heq] using hn
  · exact ht i a b hi

theorem evalStep_realizes (inputs states : Array Bool) (st : EvalState)
    (nodes : Array Node) (node : Node) (hs : st.2.2.size = nodes.size)
    (ht : Topological nodes) (hn : NodeBelow nodes.size node)
    (hr : Realizes nodes (arrayValues st.2.2)) :
    Realizes (nodes.push node) (arrayValues (evalStep inputs states st node).2.2) := by
  intro i actual hi
  rw [Array.getElem?_push] at hi
  split at hi
  · next heq =>
    have he : node = actual := Option.some.inj hi
    subst actual
    subst i
    cases node with
    | const b =>
      change (st.2.2.push b)[nodes.size]?.getD false = b
      rw [← hs, Array.getElem?_push_size]
      rfl
    | input => trivial
    | state => trivial
    | nand a b =>
      change arrayValues (evalStep inputs states st (.nand a b)).2.2 nodes.size =
        !(arrayValues (evalStep inputs states st (.nand a b)).2.2 a &&
          arrayValues (evalStep inputs states st (.nand a b)).2.2 b)
      rw [evalStep_keeps inputs states st (.nand a b) a (by simpa only [hs] using hn.1),
        evalStep_keeps inputs states st (.nand a b) b (by simpa only [hs] using hn.2)]
      change (st.2.2.push (!(arrayValues st.2.2 a && arrayValues st.2.2 b)))[nodes.size]?.getD false = _
      rw [← hs, Array.getElem?_push_size]
      rfl
  · have hb := lookup_bound hi
    have hn' : NodeBelow nodes.size actual := by
      cases actual with
      | const => trivial
      | input => trivial
      | state => trivial
      | nand a b =>
        have h := ht i a b hi
        exact ⟨Nat.lt_trans h.1 hb, Nat.lt_trans h.2 hb⟩
    apply holds_congr actual hn' hb
    · intro j hj
      exact evalStep_keeps inputs states st node j (by simpa [hs] using hj)
    · exact hr i actual hi

def OrderedFrom (offset : Nat) (nodes : List Node) : Prop :=
  ∀ (i a b : Nat), nodes[i]? = some (Node.nand a b) → a < offset+i ∧ b < offset+i

theorem ordered_head {offset : Nat} {node : Node} {nodes : List Node}
    (h : OrderedFrom offset (node::nodes)) : NodeBelow offset node := by
  cases node with
  | const => trivial
  | input => trivial
  | state => trivial
  | nand a b => simpa only [Nat.add_zero] using h 0 a b rfl

theorem ordered_tail {offset : Nat} {node : Node} {nodes : List Node}
    (h : OrderedFrom offset (node::nodes)) : OrderedFrom (offset+1) nodes := by
  intro i a b hi
  have hs : (node::nodes)[i+1]? = some (Node.nand a b) := by simpa using hi
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h (i+1) a b hs

theorem ordered_topological (nodes : Array Node) (h : Topological nodes) :
    OrderedFrom 0 nodes.toList := by
  intro i a b hi
  have hn : nodes[i]? = some (Node.nand a b) := by
    simpa only [Array.getElem?_toList] using hi
  simpa only [Nat.zero_add] using h i a b hn

theorem append_cons_nodes (nodes : Array Node) (head : Node) (tail : List Node) :
    nodes ++ (head::tail).toArray = nodes.push head ++ tail.toArray := by
  apply Array.toList_inj.mp
  simp [List.append_assoc]

theorem fold_realizes (inputs states : Array Bool) (rest : List Node)
    (nodes : Array Node) (st : EvalState) (hs : st.2.2.size = nodes.size)
    (ht : Topological nodes) (ho : OrderedFrom nodes.size rest)
    (hr : Realizes nodes (arrayValues st.2.2)) :
    Realizes (nodes ++ rest.toArray)
      (arrayValues (rest.foldl (evalStep inputs states) st).2.2) := by
  induction rest generalizing nodes st with
  | nil => simpa using hr
  | cons node rest ih =>
    have hn := ordered_head ho
    have ht' := topological_push ht hn
    have hr' := evalStep_realizes inputs states st nodes node hs ht hn hr
    have hs' : (evalStep inputs states st node).2.2.size = (nodes.push node).size := by
      rw [evalStep_size, hs, Array.size_push]
    have ho' : OrderedFrom (nodes.push node).size rest := by
      simpa only [Array.size_push] using ordered_tail ho
    have result := ih (nodes.push node) (evalStep inputs states st node) hs' ht' ho' hr'
    simpa only [List.foldl_cons, append_cons_nodes] using result

/-- The actual linear-time backend evaluator satisfies all constant/NAND
    equations of any topologically valid circuit, for every input/state vector. -/
theorem evaluate_realizes (c : Circuit) (inputs states : Array Bool)
    (ht : Topological c.nodes) : Realizes c.nodes (arrayValues (evaluate c inputs states)) := by
  have emptyTop : Topological (#[] : Array Node) := by
    intro i a b hi
    simp at hi
  have emptyReal : Realizes (#[] : Array Node) (arrayValues (#[] : Array Bool)) := by
    intro i n hi
    simp at hi
  have h := fold_realizes inputs states c.nodes.toList #[] ⟨0,0,#[]⟩ rfl
    emptyTop (ordered_topological c.nodes ht) emptyReal
  simpa only [Array.toArray_toList, Array.empty_append, evaluate_eq_fold] using h

/-- The successful production Boolean emitter is correct under the actual
    production evaluator used by independent checks and translation certificates. -/
theorem gate_evaluate_correct (e : LeanEDA.Expr) {builder after : Builder} {w : Wire}
    (hg : Good builder) (he : BoundExpr builder.circuit.nodes.size e)
    (run : gate e builder = .ok (w, after)) (inputs states : Array Bool) :
    arrayValues (evaluate after.circuit inputs states) w =
      e.eval (arrayValues (evaluate after.circuit inputs states)) := by
  have h := gate_correct e hg he run
  exact h.correct _ (evaluate_realizes _ _ _ h.good.topological)

theorem fold_size (inputs states : Array Bool) (rest : List Node) (st : EvalState) :
    (rest.foldl (evalStep inputs states) st).2.2.size = st.2.2.size + rest.length := by
  induction rest generalizing st with
  | nil => simp
  | cons n rest ih => simp [List.foldl_cons, ih, evalStep_size, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem fold_keeps (inputs states : Array Bool) (rest : List Node) (st : EvalState)
    (i : Nat) (hi : i < st.2.2.size) :
    arrayValues (rest.foldl (evalStep inputs states) st).2.2 i = arrayValues st.2.2 i := by
  induction rest generalizing st with
  | nil => rfl
  | cons n rest ih =>
    rw [List.foldl_cons, ih (evalStep inputs states st n) (by rw [evalStep_size]; omega)]
    exact evalStep_keeps inputs states st n i hi

theorem Prefix.toList {before after : Array Node} (h : Prefix before after) :
    before.toList.IsPrefix after.toList := by
  apply List.isPrefix_iff.mpr
  intro i hi
  have hb : i < before.size := by simpa only [Array.length_toList] using hi
  calc
    after.toList[i]? = after[i]? := by simp
    _ = before[i]? := h.lookup i hb
    _ = some before.toList[i] := by simp [Array.getElem?_eq_getElem hb]

/-- The production evaluator preserves all old wire values under graph append,
    including the positional input/state numbering it actually uses. -/
theorem evaluate_prefix (before after : Circuit) (inputs states : Array Bool)
    (p : Prefix before.nodes after.nodes) (i : Nat) (hi : i < before.nodes.size) :
    arrayValues (evaluate after inputs states) i = arrayValues (evaluate before inputs states) i := by
  rcases p.toList with ⟨tail, he⟩
  rw [evaluate_eq_fold, evaluate_eq_fold, ← he, List.foldl_append]
  apply fold_keeps
  simpa only [fold_size, Array.size_empty, Nat.zero_add, Array.length_toList] using hi

theorem gate_evaluate_from_original (e : LeanEDA.Expr) {builder after : Builder} {w : Wire}
    (hg : Good builder) (he : BoundExpr builder.circuit.nodes.size e)
    (run : gate e builder = .ok (w, after)) (inputs states : Array Bool) :
    arrayValues (evaluate after.circuit inputs states) w =
      e.eval (arrayValues (evaluate builder.circuit inputs states)) := by
  have h := gate_correct e hg he run
  rw [gate_evaluate_correct e hg he run inputs states]
  apply expr_eval_eq_of_scoped_agreement e _ he
  intro i hi
  exact evaluate_prefix _ _ _ _ h.grows i hi

end LeanEDA.DagProofs
