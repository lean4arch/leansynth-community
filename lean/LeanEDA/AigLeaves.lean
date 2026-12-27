import LeanEDA.DagEvalProofs

/-! Independently computed positional leaf slots.  These proofs connect the
actual linear Backend evaluator to the leaf correspondence checked after AIG
renumbering. Source names are not used as substitutes for evaluator positions. -/
namespace LeanEDA.AigLeaves
open Backend DagProofs

inductive Slot where
  | other
  | input : Nat → Slot
  | state : Nat → Slot
  deriving Repr, Inhabited, DecidableEq, BEq

def Slot.read (inputs states : Array Bool) : Slot → Option Bool
  | .other => none
  | .input i => some (inputs[i]?.getD false)
  | .state i => some (states[i]?.getD false)

abbrev Scan := MProd Nat (MProd Nat (Array Slot))

def step (scan : Scan) : Node → Scan
  | .input _ _ => ⟨scan.1+1,scan.2.1,scan.2.2.push (.input scan.1)⟩
  | .state _ _ => ⟨scan.1,scan.2.1+1,scan.2.2.push (.state scan.2.1)⟩
  | _ => ⟨scan.1,scan.2.1,scan.2.2.push .other⟩

def slots (nodes : Array Node) : Array Slot :=
  (nodes.toList.foldl step ⟨0,0,#[]⟩).2.2

structure Agrees (inputs states : Array Bool) (scan : Scan) (ev : EvalState) : Prop where
  inputPos : scan.1 = ev.1
  statePos : scan.2.1 = ev.2.1
  size : scan.2.2.size = ev.2.2.size
  values : ∀ wire slot value, scan.2.2[wire]? = some slot →
    slot.read inputs states = some value → arrayValues ev.2.2 wire = value

theorem step_agrees (inputs states : Array Bool) (scan : Scan) (ev : EvalState)
    (h : Agrees inputs states scan ev) (node : Node) :
    Agrees inputs states (step scan node) (evalStep inputs states ev node) := by
  constructor
  · cases node <;> simp [step,evalStep,h.inputPos]
  · cases node <;> simp [step,evalStep,h.statePos]
  · cases node <;> simp [step,evalStep,h.size]
  · intro wire slot value lookup read
    cases node <;> simp only [step] at lookup
    all_goals
      rw [Array.getElem?_push] at lookup
      split at lookup
      · next same =>
        cases lookup
        simp only [Slot.read] at read
        all_goals
          cases read <;> subst wire <;>
            simp [evalStep,arrayValues,h.size,h.inputPos,h.statePos]
      · next different =>
        have bound : wire < ev.2.2.size := by
          rw [← h.size]
          exact (Array.getElem?_eq_some_iff.mp lookup).choose
        rw [evalStep_keeps inputs states ev _ wire bound]
        exact h.values wire slot value lookup read

theorem fold_agrees (inputs states : Array Bool) (nodes : List Node)
    (scan : Scan) (ev : EvalState) (h : Agrees inputs states scan ev) :
    Agrees inputs states (nodes.foldl step scan)
      (nodes.foldl (evalStep inputs states) ev) := by
  induction nodes generalizing scan ev with
  | nil => exact h
  | cons node nodes ih =>
    exact ih _ _ (step_agrees inputs states scan ev h node)

theorem slots_correct (circuit : Circuit) (inputs states : Array Bool)
    (wire : Wire) (slot : Slot) (value : Bool)
    (lookup : (slots circuit.nodes)[wire]? = some slot)
    (read : slot.read inputs states = some value) :
    arrayValues (Backend.evaluate circuit inputs states) wire = value := by
  have initial : Agrees inputs states ⟨0,0,#[]⟩ ⟨0,0,#[]⟩ := by
    constructor <;> try rfl
    intro wire slot value lookup _
    simp at lookup
  rw [evaluate_eq_fold]
  exact (fold_agrees inputs states circuit.nodes.toList _ _ initial).values
    wire slot value lookup read

end LeanEDA.AigLeaves
