import LeanEDA.Lut6
import LeanEDA.Lut6Quality

/-! Deterministic bounded-cut LUT-6 technology mapping. All retained cuts are
six-feasible source-DAG boundaries. Cut ranking prefers depth, then integer
area flow, then arity. Reverse covering shares selected LUT roots. Truth tables
are generated only for selected cells by a memoized source-cone traversal, so
discarded cuts do not incur 64-row truth-table evaluation. -/
namespace LeanEDA.Lut6Mapping
open Backend

structure Options where
  policy74 : Nat := 0
  cutLimit : Nat := 16
  workLimit : Nat := 20000000
  areaPasses : Nat := 2
  areaWorkLimit : Nat := 20000000
  deriving Repr, Inhabited

structure Cut where
  leaves : Array Wire
  depth : Nat := 0
  flow : Nat := 0
  deriving Repr, Inhabited

structure Result where
  circuit : Lut6.Circuit
  candidatePairs : Nat
  retainedCuts : Nat
  truthTasks : Nat
  baseline : Lut6.Circuit
  quality : Lut6Quality.NotWorse baseline circuit
  areaPasses : Nat
  areaTrials : Nat
  areaAccepted : Nat
  areaWork : Nat
  areaExhausted : Bool
  areaFallback : Bool
  deriving Repr

instance : Inhabited Result :=
  ⟨{ circuit := default, candidatePairs := 0, retainedCuts := 0, truthTasks := 0,
     baseline := default, quality := Lut6Quality.NotWorse.refl _,
     areaPasses := 0, areaTrials := 0, areaAccepted := 0, areaWork := 0,
     areaExhausted := false, areaFallback := false }⟩

/-- Both operands are canonical ascending lists. The merger stops immediately
when a seventh distinct pin would be introduced. -/
private def mergeLeavesAux : Nat → List Wire → List Wire → Option (List Wire)
  | _, [], [] => some []
  | 0, _, _ => none
  | n+1, [], b::bs => (b :: ·) <$> mergeLeavesAux n [] bs
  | n+1, a::as, [] => (a :: ·) <$> mergeLeavesAux n as []
  | n+1, a::as, b::bs =>
    if a == b then (a :: ·) <$> mergeLeavesAux n as bs
    else if a < b then (a :: ·) <$> mergeLeavesAux n as (b::bs)
    else (b :: ·) <$> mergeLeavesAux n (a::as) bs

def mergeLeaves (left right : Array Wire) : Option (Array Wire) :=
  (mergeLeavesAux 6 left.toList right.toList).map List.toArray

private def subset (left right : Array Wire) : Bool :=
  left.all right.contains

private def better (left right : Cut) : Bool :=
  left.depth < right.depth ||
    (left.depth == right.depth && (left.flow < right.flow ||
      (left.flow == right.flow && left.leaves.size < right.leaves.size)))

private def score (depths flows references : Array Nat) (leaves : Array Wire) : Cut :=
  {leaves,
   depth := 1 + leaves.foldl (fun old wire => max old (depths[wire]?.getD 0)) 0,
   flow := 1024 + leaves.foldl
     (fun old wire => old + (flows[wire]?.getD 0) / max 1 (references[wire]?.getD 0)) 0}

/-- Subset dominance and exact duplicate elimination are safe ranking rules:
all candidates represent the same root, and pin costs are nonnegative. Equal
scores retain deterministic source traversal order. -/
private def retain (limit mode : Nat) (cuts : Array Cut) (candidate : Cut) : Array Cut := Id.run do
  if cuts.any (fun old => subset old.leaves candidate.leaves) then return cuts
  let remaining := cuts.filter (fun old => !subset candidate.leaves old.leaves)
  let mut result := #[]
  let mut inserted := false
  for old in remaining do
    if !inserted && better candidate old then
      result := result.push candidate
      inserted := true
    result := result.push old
  if !inserted then result := result.push candidate
  if mode == 0 || result.size ≤ limit || limit < 4 then return result.extract 0 limit
  -- Keep the minimum depth choice first. Reserve a quarter of the frontier
  -- for low-flow cuts within one level, without duplicating their leaves.
  let keep := limit - limit/4
  let mut chosen := result.extract 0 keep
  let sorted := (result.extract keep result.size).qsort fun l r =>
    if l.flow == r.flow then better l r else l.flow < r.flow
  for a in sorted do
    if chosen.size < limit && a.depth ≤ result[0]!.depth + 1 then chosen := chosen.push a
  for a in sorted do
    if chosen.size < limit && a.depth > result[0]!.depth + 1 then chosen := chosen.push a
  return chosen

private def fanoutReferences (source : Backend.Circuit) (live : Array Bool) : Array Nat := Id.run do
  let mut refs := Array.replicate source.nodes.size 0
  for root in Backend.liveRoots source do
    refs := refs.set! root ((refs[root]?.getD 0)+1)
  for wire in [0:source.nodes.size] do
    if live[wire]?.getD false then
      if let .nand a b := source.nodes[wire]! then
        refs := refs.set! a ((refs[a]?.getD 0)+1)
        -- Two equal pins have one consuming node, not two independent users.
        -- Counting both would discount inverter cones and hide real sharing.
        if a != b then refs := refs.set! b ((refs[b]?.getD 0)+1)
  return refs

private structure Enumeration where
  choices : Array (Array Cut)
  best : Array (Option Cut)
  candidatePairs : Nat
  retainedCuts : Nat

private structure EnumerationState where
  choices : Array (Array Cut) := #[]
  best : Array (Option Cut) := #[]
  depths : Array Nat := #[]
  flows : Array Nat := #[]
  candidatePairs : Nat := 0
  retainedCuts : Nat := 0

/-- Transfer ownership before any push. Keeping the old state accessible
during the pushes forces copy-on-write on every live NAND. -/
@[noinline] private def appendChoices (choices : Array (Array Cut))
    (best : Array (Option Cut)) (depths flows : Array Nat) (retainedCuts : Nat)
    (cuts : Array Cut) (chosen : Cut) (wire work : Nat) : EnumerationState :=
  {
        choices := choices.push
          (cuts.push {leaves := #[wire],depth := chosen.depth,flow := chosen.flow}),
        best := best.push (some chosen),
        depths := depths.push chosen.depth,
        flows := flows.push chosen.flow,
        candidatePairs := work,
        retainedCuts := retainedCuts+cuts.size}

/-- One source node is a separate monadic step. Keeping the nested cut loops
inside this helper avoids a source-length chain of `Except` continuations. -/
private def enumerateNode (source : Backend.Circuit) (options : Options)
    (live : Array Bool) (references : Array Nat) (wire : Wire)
    (state : EnumerationState) : Except String EnumerationState := do
  match source.nodes[wire]! with
  | .const _ =>
    return {state with
      choices := state.choices.push #[{leaves := #[]}],
      best := state.best.push none,
      depths := state.depths.push 0,
      flows := state.flows.push 0}
  | .input _ _ | .state _ _ =>
    return {state with
      choices := state.choices.push #[{leaves := #[wire]}],
      best := state.best.push none,
      depths := state.depths.push 0,
      flows := state.flows.push 0}
  | .nand a b =>
    if !(live[wire]?.getD false) then
      return {state with
        choices := state.choices.push #[],
        best := state.best.push none,
        depths := state.depths.push 0,
        flows := state.flows.push 0}
    else
      let mut cuts : Array Cut := #[]
      let mut work := state.candidatePairs
      for left in state.choices[a]?.getD #[] do
        for right in state.choices[b]?.getD #[] do
          if work >= options.workLimit then throw "lut6: mapping work budget exceeded"
          work := work+1
          if let some leaves := mergeLeaves left.leaves right.leaves then
            let c := score state.depths state.flows references leaves
            let tax := if options.policy74 == 2 then leaves.foldl (fun v w =>
              v + (if (state.depths[w]?.getD 0) + 1 == c.depth then 88 else 16)) 0 else 0
            cuts := retain options.cutLimit options.policy74 cuts {c with flow := c.flow + tax}
      let some chosen := cuts[0]? | throw "lut6: no feasible cut for a live NAND"
      -- The trivial boundary is available to parents, but cannot implement
      -- this node itself. It is deliberately outside subset pruning.
      return appendChoices state.choices state.best state.depths state.flows
        state.retainedCuts cuts chosen wire work

/-- Structural fuel bounds the pass, and the successful step is a direct tail
call. The native implementation therefore uses constant source traversal stack. -/
private def enumerateLoop (source : Backend.Circuit) (options : Options)
    (live : Array Bool) (references : Array Nat) :
    Nat → Wire → EnumerationState → Except String Enumeration
  | 0, _, state =>
      .ok ⟨state.choices,state.best,state.candidatePairs,state.retainedCuts⟩
  | fuel+1, wire, state =>
      match enumerateNode source options live references wire state with
      | .error message => .error message
      | .ok nextState => enumerateLoop source options live references fuel (wire+1) nextState

private def enumerate (source : Backend.Circuit) (options : Options) : Except String Enumeration :=
  let live := Backend.liveNodes source
  let references := fanoutReferences source live
  enumerateLoop source options live references source.nodes.size 0 {}

private def cover (source : Backend.Circuit) (best : Array (Option Cut)) :
    Except String (Array (Wire × Cut)) := do
  let mut needed := (Backend.liveRoots source).foldl Backend.markLive
    (Array.replicate source.nodes.size false)
  let mut selected := #[]
  for reverse in [0:source.nodes.size] do
    let wire := source.nodes.size-1-reverse
    if needed[wire]?.getD false then
      if let .nand _ _ := source.nodes[wire]! then
        let some cut := (best[wire]?.getD none) | throw "lut6: missing selected cut"
        selected := selected.push (wire,cut)
        for pin in cut.leaves do needed := Backend.markLive needed pin
  return selected.reverse

/-! Exact area recovery works on the selected LUT cover, not on source NAND
fanout or fractional area-flow scores. Every active NAND root has a reference
count from observable roots and active LUT inputs. A speculative change uses
only a sparse overlay: releasing a last reference recursively removes its
selected implementation, and adding a first reference activates it. Thus
shared LUTs are charged once, without copying or rescanning the source for
each candidate. The final independent quality gate still checks actual cells.

Each candidate considered and each reference task popped consumes one unit
of `areaWorkLimit`. Initial/reference/required-level scans are separately
bounded by the source-size limit and at most eight passes. Exhaustion discards
an unfinished trial and returns the last completed accepted cover. -/

private structure AreaState where
  chosen : Array (Option Cut)
  refs : Array Nat
  area : Nat
  passes : Nat := 0
  trials : Nat := 0
  accepted : Nat := 0
  work : Nat := 0
  exhausted : Bool := false

private structure AreaTrial where
  changes : Std.HashMap Wire Nat := {}
  area : Nat

private def isNand (source : Backend.Circuit) (wire : Wire) : Bool :=
  match source.nodes[wire]? with
  | some (.nand _ _) => true
  | _ => false

private def areaReferences (source : Backend.Circuit)
    (selected : Array (Wire × Cut)) : Array Nat := Id.run do
  let mut refs := Array.replicate source.nodes.size 0
  for root in Backend.liveRoots source do
    if isNand source root then refs := refs.set! root ((refs[root]?.getD 0)+1)
  for (_,cut) in selected do
    for pin in cut.leaves do
      if isNand source pin then refs := refs.set! pin ((refs[pin]?.getD 0)+1)
  return refs

private def trialReferences (refs : Array Nat) (trial : AreaTrial) (wire : Wire) : Nat :=
  trial.changes[wire]?.getD (refs[wire]?.getD 0)

/-- Both reference directions use an explicit work stack and structural fuel.
No source-cone depth becomes a native call-stack dependency. -/
private def changeReferences (source : Backend.Circuit)
    (chosen : Array (Option Cut)) (refs : Array Nat) (adding : Bool) :
    Nat → List Wire → AreaTrial → Nat → Except String (Option AreaTrial × Nat)
  | _, [], trial, work => .ok (some trial,work)
  | 0, _::_, _, work => .ok (none,work)
  | fuel+1, wire::rest, trial, work =>
    if !isNand source wire then
      changeReferences source chosen refs adding fuel rest trial (work+1)
    else
      let count := trialReferences refs trial wire
      if adding then
        let changed := {trial with changes := trial.changes.insert wire (count+1)}
        if count > 0 then
          changeReferences source chosen refs adding fuel rest changed (work+1)
        else
          match chosen[wire]?.getD none with
          | none => .error "lut6: area recovery cannot activate an unselected NAND"
          | some cut =>
            changeReferences source chosen refs adding fuel (cut.leaves.toList ++ rest)
              {changed with area := changed.area+1} (work+1)
      else if count == 0 then
        .error "lut6: area recovery reference count underflow"
      else
        let changed := {trial with changes := trial.changes.insert wire (count-1)}
        if count > 1 then
          changeReferences source chosen refs adding fuel rest changed (work+1)
        else
          match chosen[wire]?.getD none with
          | none => .error "lut6: area recovery cannot release an unselected NAND"
          | some cut =>
            changeReferences source chosen refs adding fuel (cut.leaves.toList ++ rest)
              {changed with area := changed.area-1} (work+1)

/-- A fixed ceiling for every source root makes each trial local. Active roots
receive their required level from the current cover; inactive roots receive a
conservative level for their retained implementation. The ascending fill also
covers cones that a later trial activates. These are unit LUT levels, not STA. -/
private def areaCeilings (source : Backend.Circuit) (state : AreaState)
    (depthBound : Nat) : Array Nat := Id.run do
  let mut required := Array.replicate source.nodes.size depthBound
  for reverse in [0:source.nodes.size] do
    let wire := source.nodes.size-1-reverse
    if state.refs[wire]?.getD 0 > 0 then
      if let some cut := state.chosen[wire]?.getD none then
        let limit := (required[wire]?.getD depthBound)-1
        for pin in cut.leaves do
          if isNand source pin then
            required := required.set! pin (min (required[pin]?.getD depthBound) limit)
  let mut ceilings := Array.replicate source.nodes.size 0
  for wire in [0:source.nodes.size] do
    if let some cut := state.chosen[wire]?.getD none then
      let level := if state.refs[wire]?.getD 0 > 0 then required[wire]?.getD depthBound
        else 1 + cut.leaves.foldl (fun old pin => max old (ceilings[pin]?.getD 0)) 0
      ceilings := ceilings.set! wire level
  return ceilings

private def fitsCeiling (ceilings : Array Nat) (wire : Wire) (cut : Cut) : Bool :=
  cut.leaves.all (fun pin => pin < wire) &&
    1 + cut.leaves.foldl (fun old pin => max old (ceilings[pin]?.getD 0)) 0 ≤
      (ceilings[wire]?.getD 0)

/-- Candidate order is the original deterministic cut order. Only a strict
area reduction wins: equal-area alternatives retain the current cover. -/
private def recoverNode (source : Backend.Circuit) (options : Options)
    (choices : Array (Array Cut)) (ceilings : Array Nat) (wire : Wire)
    (state : AreaState) : Except String AreaState := do
  if state.refs[wire]?.getD 0 == 0 then return state
  let some oldCut := state.chosen[wire]?.getD none | return state
  if state.work >= options.areaWorkLimit then return {state with exhausted := true}
  let (detached,afterDetach) ← changeReferences source state.chosen state.refs false
    (options.areaWorkLimit-state.work) oldCut.leaves.toList {area := state.area} state.work
  let some detached := detached |
    return {state with work := afterDetach, exhausted := true}
  let mut work := afterDetach
  let mut trials := state.trials
  let mut exhausted := false
  let mut bestCut := oldCut
  let mut bestTrial : Option AreaTrial := none
  let mut bestArea := state.area
  for cut in choices[wire]?.getD #[] do
    if !exhausted && cut.leaves != oldCut.leaves && cut.leaves != #[wire] then
      if work >= options.areaWorkLimit then
        exhausted := true
      else
        work := work+1
        trials := trials+1
        if fitsCeiling ceilings wire cut then
          let (trial,afterTrial) ← changeReferences source state.chosen state.refs true
            (options.areaWorkLimit-work) cut.leaves.toList detached work
          work := afterTrial
          match trial with
          | none => exhausted := true
          | some trial =>
            if trial.area < bestArea then
              bestArea := trial.area
              bestCut := cut
              bestTrial := some trial
  let mut refs := state.refs
  let mut chosen := state.chosen
  let mut accepted := state.accepted
  if let some trial := bestTrial then
    for (pin,count) in trial.changes.toList do refs := refs.set! pin count
    chosen := chosen.set! wire (some bestCut)
    accepted := accepted+1
  return {state with chosen, refs, area := bestArea, accepted, work, trials, exhausted}

private def recoverPass (source : Backend.Circuit) (options : Options)
    (choices : Array (Array Cut)) (ceilings : Array Nat) :
    Nat → AreaState → Except String AreaState
  | 0, state => .ok state
  | wire+1, state =>
    if state.exhausted then .ok state
    else
      match recoverNode source options choices ceilings wire state with
      | .error message => .error message
      | .ok next => recoverPass source options choices ceilings wire next

private def recoverPasses (source : Backend.Circuit) (options : Options)
    (choices : Array (Array Cut)) (depthBound : Nat) :
    Nat → AreaState → Except String AreaState
  | 0, state => .ok state
  | fuel+1, state =>
    if state.exhausted || state.area == 0 then .ok state
    else
      let ceilings := areaCeilings source state depthBound
      match recoverPass source options choices ceilings source.nodes.size
        {state with passes := state.passes+1} with
      | .error message => .error message
      | .ok next =>
        if next.accepted == state.accepted then .ok next
        else recoverPasses source options choices depthBound fuel next

private def recoverArea (source : Backend.Circuit) (options : Options)
    (enumeration : Enumeration) (selected : Array (Wire × Cut)) (depthBound : Nat) :
    Except String AreaState :=
  let state : AreaState := {
    chosen := enumeration.best,
    refs := areaReferences source selected, area := selected.size}
  recoverPasses source options enumeration.choices depthBound options.areaPasses state

private inductive ConeTask where
  | visit : Wire → ConeTask
  | finish : Wire → Wire → Wire → ConeTask

private abbrev Tables := Std.HashMap Wire (BitVec 64)

/-- Bounded postorder traversal with memoization. A completed NAND is one
64-bit bitwise operation. A source input/state outside the cut is an error. -/
private def truthLoop (source : Backend.Circuit) :
    Nat → List ConeTask → Tables → Nat → Except String (Tables × Nat)
  | _, [], tables, work => .ok (tables,work)
  | 0, _::_, _, _ => .error "lut6: mapping work budget exceeded"
  | fuel+1, task::rest, tables, work =>
    match task with
    | .visit wire =>
      if tables.contains wire then truthLoop source fuel rest tables (work+1)
      else
        match source.nodes[wire]? with
        | none => .error "lut6: source cone reference is out of range"
        | some (.const value) =>
          truthLoop source fuel rest (tables.insert wire (Lut6.constantTable value)) (work+1)
        | some (.nand a b) =>
          truthLoop source fuel (.visit a :: .visit b :: .finish wire a b :: rest) tables (work+1)
        | some (.input _ _) | some (.state _ _) =>
          .error "lut6: source cone crosses an unlisted input/state boundary"
    | .finish wire a b =>
      match tables[a]?,tables[b]? with
      | some left,some right =>
          truthLoop source fuel rest (tables.insert wire (~~~(left &&& right))) (work+1)
      | _,_ => .error "lut6: incomplete source cone traversal"

private def makeCell (source : Backend.Circuit) (patterns : Array (BitVec 64))
    (wire : Wire) (cut : Cut) (remaining : Nat) : Except String (Lut6.Cell × Nat) := do
  let mut tables : Tables := {}
  for slot in [0:cut.leaves.size] do
    tables := tables.insert cut.leaves[slot]! patterns[slot]!
  let (completed,work) ← truthLoop source remaining [.visit wire] tables 0
  let some table := completed[wire]? | throw "lut6: source cone did not produce its root"
  return (⟨wire,cut.leaves,table⟩,work)

/-- Explicit tail recursion also bounds the native stack when the cover has
many cells. The work counter includes successful earlier cell traversals. -/
private def makeCells (source : Backend.Circuit) (patterns : Array (BitVec 64))
    (limit : Nat) : List (Wire × Cut) → Array Lut6.Cell → Nat →
      Except String (Array Lut6.Cell × Nat)
  | [], cells, work => .ok (cells,work)
  | (wire,cut)::rest, cells, work =>
    match makeCell source patterns wire cut (limit-work) with
    | .error message => .error message
    | .ok (cell,used) => makeCells source patterns limit rest (cells.push cell) (work+used)

private structure CellBuild where
  cells : Array Lut6.Cell
  work : Nat
  fallback : Bool := false

def mapDetailed (source : Backend.Circuit) (options : Options := {}) : Except String Result := do
  if options.cutLimit == 0 || options.cutLimit > 64 then
    throw "lut6: cut limit must be in 1..64"
  if options.workLimit == 0 || options.workLimit > 1000000000 then
    throw "lut6: work limit must be in 1..1000000000"
  if options.areaPasses > 8 then
    throw "lut6: area passes must be in 0..8"
  if options.areaWorkLimit == 0 || options.areaWorkLimit > 1000000000 then
    throw "lut6: area work limit must be in 1..1000000000"
  if source.nodes.size > 1000000 then throw "lut6: source node budget (1000000) exceeded"
  Backend.check source
  let enumeration ← enumerate source options
  let selected ← cover source enumeration.best
  let patterns := (Array.range 6).map Lut6.variableTable
  let (baselineCells,baselineWork) ← makeCells source patterns options.workLimit
    selected.toList #[] enumeration.candidatePairs
  let baseline : Lut6.Circuit := ⟨source,baselineCells⟩
  Lut6.check baseline
  let recovered ← recoverArea source options enumeration selected (Lut6Quality.depth baseline)
  let built : CellBuild ← if recovered.accepted == 0 then
      pure ({cells := baselineCells, work := baselineWork} : CellBuild)
    else do
      let selected ← cover source recovered.chosen
      match makeCells source patterns options.workLimit selected.toList #[] baselineWork with
      | .ok (cells,work) => pure ({cells,work} : CellBuild)
      | .error message =>
        -- A changed cover is optional. The original mapping work budget is
        -- shared by enumeration, baseline tables, and candidate tables.
        -- A fuel error has consumed all remaining tasks, including the failed
        -- candidate, so the returned counter charges exactly the whole limit.
        if message == "lut6: mapping work budget exceeded" then
          pure ({cells := baselineCells, work := options.workLimit, fallback := true} : CellBuild)
        else throw message
  let candidate : Lut6.Circuit := ⟨source,built.cells⟩
  Lut6.check candidate
  -- Equal actual area retains the exact baseline. Unit depth and actual count
  -- are independently recomputed by Quality.select; estimates are not trusted.
  let improves := candidate.cells.size < baseline.cells.size
  -- One independent cover reconstruction checks the incremental reference
  -- accounting. An estimate mismatch cannot publish a speculative mapping.
  let counted := candidate.cells.size == recovered.area
  let considered := if improves && counted then candidate else baseline
  let result := Lut6Quality.select baseline considered
  let fallback := built.fallback || (recovered.accepted > 0 &&
    (!improves || !counted || !(decide (Lut6Quality.NotWorse baseline candidate))))
  return {
    circuit := result, baseline,
    quality := Lut6Quality.select_notWorse baseline considered,
    candidatePairs := enumeration.candidatePairs, retainedCuts := enumeration.retainedCuts,
    truthTasks := built.work-enumeration.candidatePairs,
    areaPasses := recovered.passes, areaTrials := recovered.trials,
    areaAccepted := recovered.accepted, areaWork := recovered.work,
    areaExhausted := recovered.exhausted, areaFallback := fallback}

def map (source : Backend.Circuit) (options : Options := {}) : Except String Lut6.Circuit := do
  return (← mapDetailed source options).circuit

end LeanEDA.Lut6Mapping
