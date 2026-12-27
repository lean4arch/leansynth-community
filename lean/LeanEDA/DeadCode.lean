import LeanEDA.DagEvalProofs

/-! Semantic interface of the production dead-combinational-node mask.
Wire IDs remain stable. Removed combinational slots carry arbitrary values;
kept constants/NANDs and preserved input/state leaves determine observations. -/
namespace LeanEDA.DeadCode
open Backend DagProofs

def Live (mask : Array Bool) (wire : Wire) : Prop :=
  mask[wire]?.getD false = true

def Closed (nodes : Array Node) (mask : Array Bool) : Prop :=
  ∀ i a b, nodes[i]? = some (.nand a b) → Live mask i → Live mask a ∧ Live mask b

def PartialRealizes (nodes : Array Node) (mask : Array Bool) (values : Wire → Bool) : Prop :=
  ∀ i node, nodes[i]? = some node → Live mask i → NodeHolds values i node

def LeavesAgree (nodes : Array Node) (mask : Array Bool)
    (left right : Wire → Bool) : Prop :=
  ∀ i node, nodes[i]? = some node → Live mask i →
    match node with
    | .input .. | .state .. => left i = right i
    | _ => True

/-- Erased combinational nodes occupy inert slots. Keeping every input/state
node preserves the production evaluator's positional cursors. -/
def maskedNode (mask : Array Bool) (i : Nat) (node : Node) : Node :=
  match node with
  | .input .. | .state .. => node
  | _ => if mask[i]?.getD false then node else .const false

def maskedNodesFrom (mask : Array Bool) : Nat → List Node → List Node
  | _, [] => []
  | offset, node :: nodes => maskedNode mask offset node :: maskedNodesFrom mask (offset+1) nodes

def maskedCircuit (c : Circuit) (mask : Array Bool) : Circuit :=
  {c with nodes := (maskedNodesFrom mask 0 c.nodes.toList).toArray}

end LeanEDA.DeadCode
