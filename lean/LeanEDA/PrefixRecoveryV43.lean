import LeanEDA.BitStructureV43

/-!
Automatic, checked prefix replacement for recovered bit-level carry chains.
Plans are untrusted. Every half/full-adder identity and every generated G/P
cell is checked by the proved local NAND interpreter. Prefix composition uses
the Boolean carry theorem, with exact adjacent carry endpoints. Wire images
and fanout rebuilding use RewriteCertificate's existing all-input/all-state
proofs. No circuit name, primary-input count, or benchmark-specific port order
is used to recognize an adder.
-/
namespace LeanEDA.PrefixRecoveryV43
open Backend DagProofs PrefixLocalV43 BitStructureV43

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

inductive Family where
  | koggeStone | sklansky | brentKung | sparse (group : Nat)
  deriving Repr, Inhabited, BEq, DecidableEq

def Family.name : Family → String
  | .koggeStone => "kogge-stone"
  | .sklansky => "sklansky"
  | .brentKung => "brent-kung"
  | .sparse group => s!"sparse-{group}"

structure Options where
  recovery : BitStructureV43.Options := {}
  families : Array Family := #[.sklansky,.brentKung,.koggeStone,.sparse 2,.sparse 3,.sparse 4,.sparse 8]
  useXorPropagate : Bool := false
  certificateWork : Nat := 8000000
  fanoutWork : Nat := 1000000
  deriving Repr, Inhabited

structure Pair where
  g : Ref
  p : Ref
  start : Ref
  finish : Ref
  deriving Repr, Inhabited

inductive Step where
  | base (slice : Slice) (pair : Pair)
  | join (lower upper : Nat) (pair : Pair)
  deriving Repr, Inhabited

def Step.pair : Step → Pair
  | .base _ pair | .join _ _ pair => pair

structure Root where
  segment : Nat
  mapped : Wire
  deriving Repr, Inhabited

structure Plan where
  circuit : Backend.Circuit
  steps : Array Step
  roots : Array Root
  family : Family
  xorPropagate : Bool
  widths : Array Nat
  deriving Repr, Inhabited

private structure Planning where
  builder : Builder
  steps : Array Step := #[]

private def emit (state : Planning) (expr : LeanEDA.Expr) : Except String (Ref × Planning) := do
  let (wire,builder) ← Backend.gate expr state.builder
  return (⟨wire,false⟩,{state with builder})

private def makeBase (state : Planning) (slice : Slice) (xorPropagate : Bool) :
    Except String (Nat × Planning) := do
  let (g,state) ← emit state (.conj slice.a.expr slice.b.expr)
  let (p,state) ← emit state (if xorPropagate then .xor slice.a.expr slice.b.expr
    else .disj slice.a.expr slice.b.expr)
  let id := state.steps.size
  return (id,{state with steps := state.steps.push (.base slice ⟨g,p,slice.cin,slice.cout⟩)})

private def makeJoin (state : Planning) (lower upper : Nat) : Except String (Nat × Planning) := do
  let some low := state.steps[lower]? | throw "prefix plan: invalid lower segment"
  let some high := state.steps[upper]? | throw "prefix plan: invalid upper segment"
  let low := low.pair
  let high := high.pair
  if low.finish != high.start then throw "prefix plan: nonadjacent carry segments"
  let (g,state) ← emit state (.disj high.g.expr (.conj high.p.expr low.g.expr))
  let (p,state) ← emit state (.conj high.p.expr low.p.expr)
  let id := state.steps.size
  let steps := state.steps.push (.join lower upper ⟨g,p,low.start,high.finish⟩)
  return (id,{state with steps})

private def dense (family : Family) (base : Array Nat) (initial : Planning) :
    Except String (Array Nat × Planning) := do
  let mut state := initial
  let mut ids := base
  match family with
  | .brentKung =>
    let mut stride := 1
    for _ in [:32] do
      if stride ≥ ids.size then break
      for i in [:ids.size] do
        if (i+1) % (2*stride) == 0 then
          let (id,next) ← makeJoin state ids[i-stride]! ids[i]!
          state := next
          ids := ids.set! i id
      stride := 2*stride
    stride := stride/4
    for _ in [:32] do
      if stride == 0 then break
      for i in [:ids.size] do
        if i+1 ≥ 3*stride && (i+1-stride) % (2*stride) == 0 then
          let (id,next) ← makeJoin state ids[i-stride]! ids[i]!
          state := next
          ids := ids.set! i id
      stride := stride/2
  | _ =>
    let mut stride := 1
    for _ in [:32] do
      if stride ≥ ids.size then break
      let old := ids
      for i in [:ids.size] do
        let lower := match family with
          | .sklansky => if i % (2*stride) ≥ stride then
              some ((i / (2*stride))*(2*stride)+stride-1) else none
          | _ => if i ≥ stride then some (i-stride) else none
        if let some lower := lower then
          let (id,next) ← makeJoin state old[lower]! old[i]!
          state := next
          ids := ids.set! i id
      stride := 2*stride
  return (ids,state)

private def schedule (family : Family) (base : Array Nat) (initial : Planning) :
    Except String (Array Nat × Planning) := do
  match family with
  | .sparse requested =>
    if requested < 2 || requested > 16 then throw "prefix plan: sparse group must be in 2..16"
    let group := requested
    let mut state := initial
    let mut within := base
    let mut groups := #[]
    for i in [:base.size] do
      if i % group > 0 then
        let (id,next) ← makeJoin state within[i-1]! base[i]!
        state := next
        within := within.set! i id
      if (i+1) % group == 0 || i+1 == base.size then groups := groups.push within[i]!
    let (global,next) ← dense .sklansky groups state
    state := next
    let mut ids := within
    for i in [:base.size] do
      let groupIndex := i/group
      if groupIndex > 0 then
        if (i+1) % group == 0 || i+1 == base.size then
          ids := ids.set! i global[groupIndex]!
        else
          let (id,next) ← makeJoin state global[groupIndex-1]! within[i]!
          state := next
          ids := ids.set! i id
    return (ids,state)
  | other => dense other base initial

def buildPlan (source : Backend.Circuit) (chains : Array Chain)
    (family : Family) (xorPropagate : Bool := false) : Except String Plan := do
  let mut state : Planning := {builder := {circuit := source}}
  let mut roots : Array Root := #[]
  for chain in chains do
    let mut base := #[]
    for slice in chain.slices do
      let (id,next) ← makeBase state slice xorPropagate
      state := next
      base := base.push id
    let (ids,next) ← schedule family base state
    state := next
    for id in ids do
      let pair := state.steps[id]!.pair
      let expression := .disj pair.g.expr (.conj pair.p.expr pair.start.expr)
      let expression := if pair.finish.inverted then .neg expression else expression
      let (out,next) ← emit state expression
      state := next
      roots := roots.push ⟨id,out.wire⟩
  return {
    circuit := state.builder.circuit
    steps := state.steps
    roots,family,xorPropagate
    widths := chains.map (·.slices.size)}

structure CheckedRef (builder : Builder) (ref : Ref) (expr : LeanEDA.Expr) : Type where
  correct : ∀ values, Realizes builder.circuit.nodes values → ref.value values = expr.eval values

def certifyRef (builder : Builder) (good : Good builder) (ref : Ref)
    (expr : LeanEDA.Expr) (fuel : Nat) : Except String (CheckedRef builder ref expr × Nat) := do
  let expected := if ref.inverted then .neg expr else expr
  let (checked,remaining) ← certifyExpression builder.circuit.nodes (exprPins expected)
    ref.wire expected fuel
  return (⟨by
    intro values realizes
    rw [Ref.value_of_good good realizes]
    have result := checked.correct values realizes
    cases phase : ref.inverted <;>
      simp only [expected,phase,Bool.false_eq_true,if_false,if_true,LeanEDA.Expr.eval] at result ⊢
    · exact result
    · rw [result,Bool.not_not]⟩,remaining)

structure CheckedPair (builder : Builder) (pair : Pair) : Type where
  correct : ∀ values, Realizes builder.circuit.nodes values →
    carry (pair.g.value values) (pair.p.value values) (pair.start.value values) = pair.finish.value values

private def carryExpr (slice : Slice) : LeanEDA.Expr :=
  .disj (.conj slice.a.expr slice.b.expr)
    (.conj (.disj slice.a.expr slice.b.expr) slice.cin.expr)

def certifyBase (builder : Builder) (good : Good builder) (slice : Slice)
    (pair : Pair) (xorPropagate : Bool) (fuel : Nat) :
    Except String (CheckedPair builder pair × Nat) := do
  if start : pair.start = slice.cin then
    if finish : pair.finish = slice.cout then
      let (old,remaining) ← certifyRef builder good slice.cout (carryExpr slice) fuel
      -- The sum witness is also checked. Carry-only coincidence never licenses
      -- reporting a recovered full/half-adder slice.
      let (_,remaining) ← certifyRef builder good slice.sum
        (.xor (.xor slice.a.expr slice.b.expr) slice.cin.expr) remaining
      let (g,remaining) ← certifyRef builder good pair.g (.conj slice.a.expr slice.b.expr) remaining
      let (p,remaining) ← certifyRef builder good pair.p
        (if xorPropagate then .xor slice.a.expr slice.b.expr else .disj slice.a.expr slice.b.expr) remaining
      return (⟨by
        intro values realizes
        rw [start,finish,g.correct values realizes,p.correct values realizes,old.correct values realizes]
        cases xorPropagate with
        | false => rfl
        | true =>
          exact (carry_or_xor (slice.a.value values) (slice.b.value values)
            (slice.cin.value values)).symm⟩,remaining)
    else throw "prefix certificate: base finish changed"
  else throw "prefix certificate: base start changed"

def certifyJoin (builder : Builder) (good : Good builder)
    (low high pair : Pair) (left : CheckedPair builder low) (right : CheckedPair builder high)
    (fuel : Nat) : Except String (CheckedPair builder pair × Nat) := do
  if adjacent : low.finish = high.start then
    if start : pair.start = low.start then
      if finish : pair.finish = high.finish then
        let (g,remaining) ← certifyRef builder good pair.g
          (.disj high.g.expr (.conj high.p.expr low.g.expr)) fuel
        let (p,remaining) ← certifyRef builder good pair.p (.conj high.p.expr low.p.expr) remaining
        return (⟨by
          intro values realizes
          rw [start,finish,g.correct values realizes,p.correct values realizes]
          change carry (high.g.value values || (high.p.value values && low.g.value values))
            (high.p.value values && low.p.value values) (low.start.value values) = _
          rw [carry_compose,left.correct values realizes,adjacent,right.correct values realizes]⟩,remaining)
      else throw "prefix certificate: joined finish changed"
    else throw "prefix certificate: joined start changed"
  else throw "prefix certificate: nonadjacent prefix composition"

structure CertifiedStep (builder : Builder) where
  pair : Pair
  certificate : CheckedPair builder pair

def checkSteps (builder : Builder) (good : Good builder) (plan : Plan) (fuel : Nat) :
    Except String (Array (CertifiedStep builder) × Nat) := do
  let mut checked : Array (CertifiedStep builder) := #[]
  let mut remaining := fuel
  for step in plan.steps do
    if remaining == 0 then throw "prefix certificate: work budget exceeded"
    remaining := remaining-1
    match step with
    | .base slice pair =>
      let (cert,left) ← certifyBase builder good slice pair plan.xorPropagate remaining
      remaining := left
      checked := checked.push ⟨pair,cert⟩
    | .join low high pair =>
      let some lower := checked[low]? | throw "prefix certificate: forward/invalid lower segment"
      let some upper := checked[high]? | throw "prefix certificate: forward/invalid upper segment"
      let (cert,left) ← certifyJoin builder good lower.pair upper.pair pair
        lower.certificate upper.certificate remaining
      remaining := left
      checked := checked.push ⟨pair,cert⟩
  return (checked,remaining)

private def checkBuilder (circuit : Backend.Circuit) :
    Except String {builder : Builder // Good builder ∧ builder.circuit = circuit} := do
  Backend.check circuit
  let builder : Builder := {circuit}
  if zero : circuit.nodes[0]? = some (.const false) then
    if one : circuit.nodes[1]? = some (.const true) then
      if topo : NetlistReadback.topologyOK circuit.nodes = true then
        return ⟨builder,⟨zero,one,NetlistReadback.topologyOK_sound topo,by simp [builder]⟩,rfl⟩
      else throw "prefix certificate: generated graph is not topological"
    else throw "prefix certificate: missing true constant"
  else throw "prefix certificate: missing false constant"

private def checkPrefix (source target : Backend.Circuit) :
    Except String (PLift (Prefix source.nodes target.nodes)) := do
  if sizes : source.nodes.size ≤ target.nodes.size then
    if same : ∀ i : Fin source.nodes.size, target.nodes[i.val]? = source.nodes[i.val]? then
      return ⟨⟨sizes,fun i bound => same ⟨i,bound⟩⟩⟩
    else throw "prefix certificate: original graph prefix was changed"
  else throw "prefix certificate: original graph prefix was truncated"

def patchRoot (source : Backend.Circuit) (builder : Builder) (good : Good builder)
    (grows : Prefix source.nodes builder.circuit.nodes)
    (image : RewriteCertificate.Image source builder.circuit)
    (step : CertifiedStep builder) (mapped : Wire) (fuel : Nat) :
    Except String (RewriteCertificate.Image source builder.circuit × Nat) := do
  let pair := step.pair
  let expression := .disj pair.g.expr (.conj pair.p.expr pair.start.expr)
  let expected := if pair.finish.inverted then .neg expression else expression
  let (out,remaining) ← certifyExpression builder.circuit.nodes (exprPins expected) mapped expected fuel
  if oldBound : pair.finish.wire < source.nodes.size then
    if newBound : mapped < builder.circuit.nodes.size then
      return (image.patch pair.finish.wire mapped newBound (by
        intro inputs states
        let values := DagProofs.arrayValues (Backend.evaluate builder.circuit inputs states)
        have realizes := evaluate_realizes builder.circuit inputs states good.topological
        have generated := out.correct values realizes
        have carrySame := step.certificate.correct values realizes
        have original := Ref.value_of_good good realizes pair.finish
        change carry (pair.g.value values) (pair.p.value values) (pair.start.value values) =
          pair.finish.value values at carrySame
        rw [original] at carrySame
        have eq : values mapped = values pair.finish.wire := by
          cases phase : pair.finish.inverted <;>
            simp only [expected,phase,Bool.false_eq_true,if_false,if_true,LeanEDA.Expr.eval] at generated
          · have same : expression.eval values = values pair.finish.wire := by
              simpa only [expression,LeanEDA.Expr.eval,Ref.value,carry,phase,if_false] using carrySame
            exact generated.trans same
          · have same : expression.eval values = !(values pair.finish.wire) := by
              simpa only [expression,LeanEDA.Expr.eval,Ref.value,carry,phase,if_true] using carrySame
            rw [same,Bool.not_not] at generated
            exact generated
        exact eq.trans (evaluate_prefix source builder.circuit inputs states grows
          pair.finish.wire oldBound)),remaining)
    else throw "prefix certificate: mapped carry is out of range"
  else throw "prefix certificate: original carry is out of range"

structure Candidate (source : Backend.Circuit) where
  certificate : RewriteCertificate.Certified source
  family : Family
  widths : Array Nat
  prefixCells : Nat
  certificateWork : Nat
  rebuiltFanouts : Nat

def Candidate.json {source : Backend.Circuit} (candidate : Candidate source) : Lean.Json :=
  Lean.Json.mkObj [
    ("family",Lean.toJson candidate.family.name),("recovered_widths",Lean.toJson candidate.widths),
    ("prefix_segments",Lean.toJson candidate.prefixCells),
    ("certificate_work",Lean.toJson candidate.certificateWork),
    ("rebuilt_fanouts",Lean.toJson candidate.rebuiltFanouts),
    ("proof_scope",Lean.toJson "all actual input/state valuations; checked adder cuts, carry composition, wire image and fanout propagation")]

def certifyPlan (source : Backend.Circuit) (plan : Plan) (options : Options := {}) :
    Except String (Candidate source) := do
  Backend.check source
  let validated ← checkBuilder plan.circuit
  let builder := validated.val
  let good := validated.property.1
  let prefixCheck ← checkPrefix source builder.circuit
  let grows := prefixCheck.down
  let (steps,remaining) ← checkSteps builder good plan options.certificateWork
  let mut remaining := remaining
  let mut image := (RewriteCertificate.Image.refl source).grow builder.circuit grows
  for root in plan.roots do
    let some step := steps[root.segment]? | throw "prefix certificate: root has no checked segment"
    let (next,left) ← patchRoot source builder good grows image step root.mapped remaining
    image := next
    remaining := left
  let sourceOrdered := RewriteCertificate.prefix_topological grows good.topological
  let mut fanout : RewriteCertificate.FanoutState source builder.circuit := {
    builder,good,grows := Prefix.refl _,image }
  for wire in [:source.nodes.size] do
    if fanout.visited ≥ options.fanoutWork then
      throw "prefix certificate: complete fanout propagation exceeds configured work budget"
    fanout ← RewriteCertificate.propagateStep sourceOrdered fanout wire
  let certificate ← RewriteCertificate.certify fanout.image
  return {
    certificate
    family := plan.family
    widths := plan.widths
    prefixCells := plan.steps.size
    certificateWork := options.certificateWork-remaining
    rebuiltFanouts := fanout.rebuilt}

structure Statistics where
  recovery : BitStructureV43.Statistics := {}
  proposed : Nat := 0
  accepted : Nat := 0
  refusals : Array String := #[]
  deriving Repr, Inhabited

def Statistics.json (stats : Statistics) : Lean.Json := stats.recovery.json.mergeObj (Lean.Json.mkObj [
  ("schema",Lean.toJson "leaneda.prefix-recovery.v43"),
  ("proposed",Lean.toJson stats.proposed),("accepted",Lean.toJson stats.accepted),
  ("refusals",Lean.toJson stats.refusals)])

def candidates (source : Backend.Circuit) (options : Options := {}) :
    Except String (Array (Candidate source) × Statistics) := do
  Backend.check source
  let (chains,recovery) := BitStructureV43.recover source options.recovery
  let mut stats : Statistics := {recovery}
  let mut result := #[]
  if chains.isEmpty then return (result,stats)
  for family in options.families do
    stats := {stats with proposed := stats.proposed+1}
    match buildPlan source chains family options.useXorPropagate with
    | .error message => stats := {stats with refusals := stats.refusals.push (family.name ++ ": " ++ message)}
    | .ok plan =>
      match certifyPlan source plan options with
      | .error message => stats := {stats with refusals := stats.refusals.push (family.name ++ ": " ++ message)}
      | .ok candidate =>
        result := result.push candidate
        stats := {stats with accepted := stats.accepted+1}
  return (result,stats)

end LeanEDA.PrefixRecoveryV43
