import LeanEDA.DagEvalProofs

/-! Positional primary-input semantics of the actual backend evaluator.
Node names and source bit labels do not determine the input-array position;
the number of preceding primary-input nodes does. -/
namespace LeanEDA.InputEvaluation
open Backend DagProofs

def isPrimaryInput : Node → Bool
  | .input .. => true
  | _ => false

def inputCount (nodes : Array Node) : Nat := nodes.toList.countP isPrimaryInput

/-- The production evaluator's input cursor counts only primary-input nodes. -/
theorem fold_inputCount (inputs states : Array Bool) (nodes : List Node) (st : EvalState) :
    (nodes.foldl (evalStep inputs states) st).1 = st.1 + nodes.countP isPrimaryInput := by
  induction nodes generalizing st with
  | nil => simp
  | cons node nodes ih =>
    rw [List.foldl_cons, ih]
    cases node <;> simp [evalStep, isPrimaryInput, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- Metadata outside the node array does not affect the actual evaluator. -/
theorem evaluate_eq_of_nodes_eq (before after : Circuit)
    (same : before.nodes = after.nodes) (inputs states : Array Bool) :
    evaluate before inputs states = evaluate after inputs states := by
  rw [evaluate_eq_fold, evaluate_eq_fold, same]

/-- A freshly appended input reads the next positional input bit, independently
of source name/bit labels and independently of other node kinds in the prefix. -/
theorem evaluate_push_input (before : Circuit) (name : String) (bit : Nat)
    (inputs states : Array Bool) :
    arrayValues (evaluate {before with nodes := before.nodes.push (.input name bit)} inputs states)
      before.nodes.size = inputs[inputCount before.nodes]?.getD false := by
  rw [evaluate_eq_fold]
  simp only [Array.push_toList, List.foldl_append, List.foldl_cons, List.foldl_nil, evalStep]
  have size : (before.nodes.toList.foldl (evalStep inputs states) ⟨0,0,#[]⟩).2.2.size =
      before.nodes.size := by simp only [fold_size, Array.size_empty, Nat.zero_add, Array.length_toList]
  unfold arrayValues
  rw [← size, Array.getElem?_push_size]
  simp only [Option.getD_some, fold_inputCount, Nat.zero_add, inputCount]

/-- Appending further nodes cannot change the newly allocated input's value. -/
theorem evaluate_input_prefix (before after : Circuit) (name : String) (bit : Nat)
    (hp : Prefix (before.nodes.push (.input name bit)) after.nodes)
    (inputs states : Array Bool) :
    arrayValues (evaluate after inputs states) before.nodes.size =
      inputs[inputCount before.nodes]?.getD false := by
  rw [evaluate_prefix {before with nodes := before.nodes.push (.input name bit)} after
    inputs states hp before.nodes.size (by simp)]
  exact evaluate_push_input before name bit inputs states

/-- Within an input-only suffix the wire and positional input cursors advance
in lockstep. Existing values and input/state cursor offsets are arbitrary. -/
theorem fold_inputOnly_at (inputs states : Array Bool) (nodes : List Node) (st : EvalState)
    (onlyInputs : ∀ node ∈ nodes, isPrimaryInput node = true)
    (i : Nat) (bound : i < nodes.length) :
    arrayValues (nodes.foldl (evalStep inputs states) st).2.2 (st.2.2.size + i) =
      inputs[st.1+i]?.getD false := by
  induction nodes generalizing st i with
  | nil => simp at bound
  | cons node nodes ih =>
    have head : isPrimaryInput node = true := onlyInputs node (by simp)
    have tail : ∀ node ∈ nodes, isPrimaryInput node = true :=
      fun node member => onlyInputs node (List.mem_cons_of_mem _ member)
    cases node with
    | const => simp [isPrimaryInput] at head
    | state => simp [isPrimaryInput] at head
    | nand => simp [isPrimaryInput] at head
    | input name bit =>
      cases i with
      | zero =>
        simp only [Nat.add_zero, List.foldl_cons]
        rw [fold_keeps inputs states nodes (evalStep inputs states st (.input name bit))
          st.2.2.size (by simp [evalStep])]
        simp [evalStep, arrayValues]
      | succ i =>
        have bound' : i < nodes.length := by simpa using bound
        have result := ih (evalStep inputs states st (.input name bit)) tail i bound'
        simpa [List.foldl_cons, evalStep, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using result

/-- After the two initial constant nodes, the i-th allocated input wire reads
exactly original input-array bit i. Names and per-signal bit labels are arbitrary. -/
theorem evaluate_inputOnly_tail (circuit : Circuit) (nodes : List Node)
    (shape : circuit.nodes.toList = [.const false, .const true] ++ nodes)
    (onlyInputs : ∀ node ∈ nodes, isPrimaryInput node = true)
    (inputs states : Array Bool) (i : Nat) (bound : i < nodes.length) :
    arrayValues (evaluate circuit inputs states) (2+i) = inputs[i]?.getD false := by
  rw [evaluate_eq_fold, shape, List.foldl_append]
  simpa [List.foldl_cons, List.foldl_nil, evalStep] using
    fold_inputOnly_at inputs states nodes ⟨0,0,#[false,true]⟩ onlyInputs i bound

end LeanEDA.InputEvaluation
