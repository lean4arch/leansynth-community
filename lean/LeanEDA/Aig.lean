import LeanEDA.AigTypes

/-! A complemented-edge AIG pass with structural hashing, Boolean identities,
bounded local absorption/consensus rewrites, and level-driven AND balancing.
This module proposes a rewired NAND circuit and local cut witnesses. It does
not certify its own output: AigCertificate independently checks every original
NAND equation against the actual proposed target graph. -/
namespace LeanEDA.Aig
open Backend

private structure State where
  nodes : Array Aig.Node := #[.zero]
  levels : Array Nat := #[0]
  sharing : Std.HashMap (Lit × Lit) Nat := {}
  image : Array Lit := #[]
  cuts : Array (List Nat) := #[]
  statistics : Statistics := {}

private abbrev OptimizeM := StateT State (Except String)

private def zero : Lit := ⟨0,false⟩
private def one : Lit := ⟨0,true⟩

private def charge (options : Options) : OptimizeM Unit := do
  let state ← get
  if state.statistics.work >= options.workLimit then
    throw "aig: optimization work budget exceeded"
  set {state with statistics := {state.statistics with work := state.statistics.work+1}}

private def level (state : State) (literal : Lit) : Nat :=
  state.levels[literal.node]?.getD 0

private def normalized (a b : Lit) : Lit × Lit :=
  if a.code ≤ b.code then (a,b) else (b,a)

/-- Primitive AIG hashing never applies a recursive rewrite. That restriction
keeps a proposed local witness boundary valid even when the outer pass balances
or rewrites a larger cone. -/
private def andBasicReference (options : Options) (a b : Lit) : OptimizeM Lit := do
  charge options
  if a == zero || b == zero then
    modify fun state => {state with statistics :=
      {state.statistics with constantFolds := state.statistics.constantFolds+1}}
    return zero
  if a == one || b == one then
    modify fun state => {state with statistics :=
      {state.statistics with constantFolds := state.statistics.constantFolds+1}}
    return if a == one then b else a
  if a == b then
    modify fun state => {state with statistics :=
      {state.statistics with idempotentFolds := state.statistics.idempotentFolds+1}}
    return a
  if a == b.flip then
    modify fun state => {state with statistics :=
      {state.statistics with complementFolds := state.statistics.complementFolds+1}}
    return zero
  let state ← get
  let key := normalized a b
  if let some found := state.sharing[key]? then
    set {state with statistics :=
      {state.statistics with structuralHits := state.statistics.structuralHits+1}}
    return ⟨found,false⟩
  if state.nodes.size >= 1000000 then throw "aig: node budget (1000000) exceeded"
  let node := state.nodes.size
  set {state with
    nodes := state.nodes.push (.andGate key.1 key.2),
    levels := state.levels.push (1 + max (level state a) (level state b)),
    sharing := state.sharing.insert key node,
    statistics := {state.statistics with andNodes := state.statistics.andNodes+1}}
  return ⟨node,false⟩


/-- Keep one owned state across insertion. The retained reference and equality
below preserve every return value, statistic, work charge and error. Reading
levels before the record update also releases the old state before mutation. -/
private def andBasic (options : Options) (a b : Lit) : OptimizeM Lit := fun initial => do
  let (_,state) ← charge options initial
  if a == zero || b == zero then
    return (zero,{state with statistics :=
      {state.statistics with constantFolds := state.statistics.constantFolds+1}})
  if a == one || b == one then
    return ((if a == one then b else a),{state with statistics :=
      {state.statistics with constantFolds := state.statistics.constantFolds+1}})
  if a == b then
    return (a,{state with statistics :=
      {state.statistics with idempotentFolds := state.statistics.idempotentFolds+1}})
  if a == b.flip then
    return (zero,{state with statistics :=
      {state.statistics with complementFolds := state.statistics.complementFolds+1}})
  let key := normalized a b
  if let some found := state.sharing[key]? then
    return (⟨found,false⟩,{state with statistics :=
      {state.statistics with structuralHits := state.statistics.structuralHits+1}})
  if state.nodes.size >= 1000000 then throw "aig: node budget (1000000) exceeded"
  let node := state.nodes.size
  let nodeLevel := 1 + max (level state a) (level state b)
  return (⟨node,false⟩,{state with
    nodes := state.nodes.push (.andGate key.1 key.2),
    levels := state.levels.push nodeLevel,
    sharing := state.sharing.insert key node,
    statistics := {state.statistics with andNodes := state.statistics.andNodes+1}})

/-- The ownership-oriented implementation is universally equal to the v0.24
primitive, including budget failures and complete successor states. -/
theorem andBasic_reference_eq (options : Options) (a b : Lit) :
    andBasic options a b = andBasicReference options a b := by
  funext initial
  cases result : charge options initial with
  | error error =>
      simp [andBasic, andBasicReference, StateT.bind, StateT.lift,
        StateT.pure, Bind.bind, Except.bind, result]
  | ok pair =>
      rcases pair with ⟨token,state⟩
      cases token
      simp [andBasic, andBasicReference, StateT.bind, StateT.lift,
        StateT.pure, StateT.get, StateT.set, StateT.modifyGet,
        Bind.bind, Pure.pure, Except.bind, Except.pure, get, set, modify, modifyGet, result]
      repeat' (split <;> simp_all [StateT.bind, StateT.pure, StateT.get, StateT.set,
        StateT.modifyGet, StateT.lift, MonadStateOf.modifyGet, MonadStateOf.get,
        MonadStateOf.set, Bind.bind, Pure.pure, Except.bind, Except.pure, getThe, throw, throwThe, MonadExceptOf.throw])

private def uniqueNodes (literals : List Lit) : List Nat :=
  ((literals.map Lit.node).filter (· != 0)).eraseDups

/-- Inspect one actual AIG AND and a second literal. Every rewrite uses at
most its two children and the second literal as independent witness pins. -/
private def absorption (options : Options) (a b : Lit) :
    OptimizeM (Option (Lit × List Nat)) := do
  let state ← get
  let some (.andGate x y) := state.nodes[a.node]? | return none
  let result ← if !a.inverted then
      if b == x || b == y then pure (some a)
      else if b == x.flip || b == y.flip then pure (some zero)
      else pure none
    else if b == x.flip || b == y.flip then pure (some b)
    else if b == x then pure (some (← andBasic options b y.flip))
    else if b == y then pure (some (← andBasic options b x.flip))
    else pure none
  if let some result := result then
    modify fun state => {state with statistics :=
      {state.statistics with absorptionRewrites := state.statistics.absorptionRewrites+1}}
    return some (result,uniqueNodes [x,y,b])
  return none

/-- De Morgan consensus: ~(x & y) & ~(x & ~y) = ~x.
Both parent pin orders are considered; witness checking does not trust this
pattern recognizer. -/
private def consensus (a b : Lit) : OptimizeM (Option (Lit × List Nat)) := do
  if !a.inverted || !b.inverted then return none
  let state ← get
  let some (.andGate x y) := state.nodes[a.node]? | return none
  let some (.andGate z w) := state.nodes[b.node]? | return none
  let result := if x == z && y == w.flip then some x.flip
    else if x == w && y == z.flip then some x.flip
    else if y == z && x == w.flip then some y.flip
    else if y == w && x == z.flip then some y.flip
    else none
  if let some result := result then
    modify fun state => {state with statistics :=
      {state.statistics with absorptionRewrites := state.statistics.absorptionRewrites+1}}
    return some (result,uniqueNodes [x,y,z,w])
  return none

/-- At most six bounded expansions. Negative AND edges are genuine Boolean
boundaries and are never flattened through De Morgan without a rewrite. -/
private def flatten (options : Options) : Nat → Array Lit → OptimizeM (Array Lit)
  | 0, leaves => pure leaves
  | fuel+1, leaves => do
    if leaves.size >= options.cutLimit then return leaves
    let state ← get
    let mut chosen : Option Nat := none
    let mut largest := 0
    for index in [:leaves.size] do
      let literal := leaves[index]!
      if !literal.inverted then
        if let some (.andGate ..) := state.nodes[literal.node]? then
          let depth := level state literal
          if chosen.isNone || depth > largest then
            chosen := some index
            largest := depth
    let some index := chosen | return leaves
    charge options
    let literal := leaves[index]!
    let some (.andGate x y) := state.nodes[literal.node]? | return leaves
    let next := (leaves.extract 0 index) ++ #[x,y] ++ (leaves.extract (index+1) leaves.size)
    flatten options fuel next

private def lessLevel (state : State) (a b : Lit) : Bool :=
  level state a < level state b || (level state a == level state b && a.code < b.code)

/-- Huffman-style pairing of the currently earliest two bounded boundary
literals. Costs are AIG levels; technology-specific LUT timing is a later pass. -/
private def balanceLeaves (options : Options) : Nat → Array Lit → OptimizeM Lit
  | 0, _ => throw "aig: internal balancing fuel exhausted"
  | fuel+1, leaves => do
    if leaves.isEmpty then return one
    if leaves.size == 1 then return leaves[0]!
    let state ← get
    let sorted := leaves.qsort (lessLevel state)
    let joined ← andBasic options sorted[0]! sorted[1]!
    balanceLeaves options fuel ((sorted.extract 2 sorted.size).push joined)

private def optimizedAnd (options : Options) (a b : Lit) :
    OptimizeM (Lit × List Nat) := do
  let baseline ← andBasic options a b
  -- Identities already applied by the primitive need only the original two
  -- boundary values and do not need a larger local cone.
  if baseline == zero || baseline == one || baseline == a || baseline == b then
    return (baseline,uniqueNodes [a,b])
  if options.rewrite then
    if let some rewritten ← absorption options a b then return rewritten
    if let some rewritten ← absorption options b a then return rewritten
    if let some rewritten ← consensus a b then return rewritten
  if !options.balance then return (baseline,uniqueNodes [a,b])
  let leaves ← flatten options options.cutLimit #[a,b]
  let unique := leaves.toList.eraseDups
  -- A complemented pair annihilates the complete conjunction regardless of
  -- pairing order. This also avoids missing a cancellation hidden by sharing.
  if unique.any (fun literal => unique.contains literal.flip) then
    modify fun state => {state with statistics :=
      {state.statistics with complementFolds := state.statistics.complementFolds+1}}
    return (zero,uniqueNodes leaves.toList)
  let candidate ← balanceLeaves options (options.cutLimit+1) unique.toArray
  let state ← get
  if level state candidate ≤ level state baseline then
    if candidate != baseline then
      modify fun state => {state with statistics :=
        {state.statistics with balanceChanges := state.statistics.balanceChanges+1}}
    return (candidate,uniqueNodes leaves.toList)
  return (baseline,uniqueNodes [a,b])

private def convertNode (source : Circuit) (options : Options) (wire : Nat)
    (state : State) : Except String State := do
  let action : OptimizeM Unit := do
    charge options
    let some node := source.nodes[wire]? | throw "aig: missing original node"
    let (literal,cut) ← match node with
      | .const value => pure (⟨0,value⟩,[])
      | .input name bit | .state name bit => do
        let state ← get
        if state.nodes.size >= 1000000 then throw "aig: node budget (1000000) exceeded"
        let literal : Lit := ⟨state.nodes.size,false⟩
        let next := match node with
          | .input .. => Aig.Node.input name bit
          | _ => Aig.Node.state name bit
        set {state with nodes := state.nodes.push next, levels := state.levels.push 0}
        pure (literal,[])
      | .nand left right => do
        let state ← get
        let some a := state.image[left]? | throw "aig: non-topological original edge"
        let some b := state.image[right]? | throw "aig: non-topological original edge"
        modify fun state => {state with statistics :=
          {state.statistics with sourceNands := state.statistics.sourceNands+1}}
        let (value,cut) ← optimizedAnd options a b
        pure (value.flip,cut)
    modify fun state => {state with image := state.image.push literal, cuts := state.cuts.push cut}
  return (← action.run state).2

private def convertLoop (source : Circuit) (options : Options) :
    Nat → Nat → State → Except String State
  | 0, _, state => .ok state
  | fuel+1, wire, state =>
    match convertNode source options wire state with
    | .error message => .error message
    | .ok next => convertLoop source options fuel (wire+1) next

private def liveAndCount (source : Circuit) (state : State) : Nat := Id.run do
  let mut live := Array.replicate state.nodes.size false
  for root in Backend.liveRoots source do
    if let some literal := state.image[root]? then live := live.set! literal.node true
  let mut count := 0
  for reverse in [:state.nodes.size] do
    let wire := state.nodes.size-1-reverse
    if live[wire]?.getD false then
      if let some (.andGate left right) := state.nodes[wire]? then
        count := count+1
        live := (live.set! left.node true).set! right.node true
  return count

private structure LowerState where
  builder : Backend.Builder := {}
  positive : Array Wire := #[0]
  negative : Array Wire := #[1]

private def lowered (state : LowerState) (literal : Lit) : Wire :=
  (if literal.inverted then state.negative else state.positive)[literal.node]?.getD 0

/-- Retained v0.24 lowering body for the executable equality audit. -/
private def lowerNodeReference (node : Aig.Node) (state : LowerState) : Except String LowerState := do
  let action : Backend.Build (Wire × Wire) := do
    match node with
    | .zero => pure (0,1)
    | .input name bit =>
      let positive ← Backend.fresh (.input name bit)
      let negative ← Backend.nand positive positive
      pure (positive,negative)
    | .state name bit =>
      let positive ← Backend.fresh (.state name bit)
      let negative ← Backend.nand positive positive
      pure (positive,negative)
    | .andGate a b =>
      let negative ← Backend.nand (lowered state a) (lowered state b)
      let positive ← Backend.nand negative negative
      pure (positive,negative)
  let ((positive,negative),builder) ← action.run state.builder
  return {builder,positive := state.positive.push positive,negative := state.negative.push negative}


/-- Separate the builder from the image arrays before the builder action runs.
This releases the old enclosing state and allows unique arrays to be updated
in place; the equation below proves that no logical behavior changes. -/
private def lowerNode (node : Aig.Node) (state : LowerState) : Except String LowerState := do
  let builder := state.builder
  let positiveImage := state.positive
  let negativeImage := state.negative
  let read := fun (literal : Lit) =>
    (if literal.inverted then negativeImage else positiveImage)[literal.node]?.getD 0
  let action : Backend.Build (Wire × Wire) := do
    match node with
    | .zero => pure (0,1)
    | .input name bit =>
      let positive ← Backend.fresh (.input name bit)
      let negative ← Backend.nand positive positive
      pure (positive,negative)
    | .state name bit =>
      let positive ← Backend.fresh (.state name bit)
      let negative ← Backend.nand positive positive
      pure (positive,negative)
    | .andGate a b =>
      let negative ← Backend.nand (read a) (read b)
      let positive ← Backend.nand negative negative
      pure (positive,negative)
  let ((positive,negative),builder) ← action.run builder
  return {builder,positive := positiveImage.push positive,negative := negativeImage.push negative}

/-- Field lifetime changes preserve the complete lowering function. -/
theorem lowerNode_reference_eq (node : Aig.Node) (state : LowerState) :
    lowerNode node state = lowerNodeReference node state := by
  rfl

private def lowerLoop (nodes : Array Aig.Node) :
    Nat → Nat → LowerState → Except String LowerState
  | 0, _, state => .ok state
  | fuel+1, wire, state =>
    match nodes[wire]? with
    | none => .error "aig: missing AIG node during NAND lowering"
    | some node =>
      match lowerNode node state with
      | .error message => .error message
      | .ok next => lowerLoop nodes fuel (wire+1) next

/-- Produce an untrusted proposal. All original leaves are kept in their
allocation order. Historical AIG nodes remain available as local proof
witnesses; only live roots and cones are emitted by the existing backend DCE.
The caller must invoke the independent AigCertificate admission gate. -/
def optimize (source : Circuit) (options : Options := {}) : Except String Proposal := do
  if options.cutLimit < 2 || options.cutLimit > 6 then throw "aig: cut limit must be in 2..6"
  if options.workLimit == 0 || options.workLimit > 1000000000 then
    throw "aig: work limit must be in 1..1000000000"
  if source.nodes.size > 1000000 then throw "aig: source node budget (1000000) exceeded"
  Backend.check source
  let state ← convertLoop source options source.nodes.size 0 {}
  let loweredState ← lowerLoop state.nodes (state.nodes.size-1) 1 {}
  let image := state.image.map (lowered loweredState)
  let cuts := state.cuts.map fun pins =>
    -- The earlier polarity is the actual cut boundary: for a PI it is the
    -- positive wire, but an AND is first lowered to its negative NAND wire.
    -- Stopping at the later polarity would not cover the earlier one's cone.
    (pins.map (fun pin => min (loweredState.positive[pin]?.getD 0)
      (loweredState.negative[pin]?.getD 0))).eraseDups
  let circuit := rewire source loweredState.builder.circuit.nodes image
  Backend.check circuit
  return {
    circuit := circuit
    image := image
    cuts := cuts
    statistics := {state.statistics with liveAndNodes := liveAndCount source state}}

end LeanEDA.Aig
