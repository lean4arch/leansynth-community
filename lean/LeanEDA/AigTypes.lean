import LeanEDA.Backend

/-! Concrete proposal types for the pure-Lean AIG optimizer. Complementation
is an edge bit. Proposals remain untrusted until AigCertificate checks them. -/
namespace LeanEDA.Aig
open Backend

structure Lit where
  node : Nat
  inverted : Bool := false
  deriving Repr, Inhabited, BEq, Hashable, DecidableEq

def Lit.flip (literal : Lit) : Lit := {literal with inverted := !literal.inverted}
def Lit.code (literal : Lit) : Nat := 2 * literal.node + if literal.inverted then 1 else 0

inductive Node where
  | zero
  | input : String → Nat → Node
  | state : String → Nat → Node
  | andGate : Lit → Lit → Node
  deriving Repr, Inhabited

structure Options where
  balance : Bool := true
  rewrite : Bool := true
  cutLimit : Nat := 6
  workLimit : Nat := 20000000
  deriving Repr, Inhabited

structure Statistics where
  sourceNands : Nat := 0
  andNodes : Nat := 0
  liveAndNodes : Nat := 0
  structuralHits : Nat := 0
  constantFolds : Nat := 0
  idempotentFolds : Nat := 0
  complementFolds : Nat := 0
  absorptionRewrites : Nat := 0
  balanceChanges : Nat := 0
  work : Nat := 0
  deriving Repr, Inhabited

def imageAt (image : Array Wire) (wire : Wire) : Wire := image[wire]?.getD 0

def remapBus (image : Array Wire) (bus : Bus) : Bus :=
  Bus.ofArray (bus.bits.map (imageAt image))

def remapPort (image : Array Wire) (port : Port) : Port :=
  {port with bus := remapBus image port.bus}

def remapFlop (image : Array Wire) (flop : DFF) : DFF :=
  {q := imageAt image flop.q, d := imageAt image flop.d,
   clock := imageAt image flop.clock,
   asyncReset := flop.asyncReset.map fun (wire,high,value) =>
     (imageAt image wire,high,value)}

/-- Reconnect every externally observable or state-related source field.
Leaf allocation order is a separate independently checked property. -/
def rewire (source : Circuit) (nodes : Array Backend.Node) (image : Array Wire) : Circuit :=
  {source with
    nodes := nodes,
    inputs := source.inputs.map (remapPort image),
    outputs := source.outputs.map (remapPort image),
    flops := source.flops.map (remapFlop image),
    initialValues := source.initialValues.map fun (wire,value) => (imageAt image wire,value)}

structure Proposal where
  circuit : Circuit
  image : Array Wire
  cuts : Array (List Wire)
  statistics : Statistics
  deriving Repr, Inhabited

end LeanEDA.Aig
