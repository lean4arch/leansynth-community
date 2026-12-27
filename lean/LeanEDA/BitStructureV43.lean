import LeanEDA.PrefixLocalV43

/-!
Name-independent recovery of half/full-adder carry chains from actual NAND
DAGs.  Three-input cuts recognize XOR/majority truth functions, including
complemented inputs/outputs and inverter aliases.  This is an untrusted
proposal generator: PrefixRecoveryV43 rechecks every admitted slice.

References: mockturtle extract_adders / cut_enumeration documentation;
Brent & Kung, A Regular Layout for Parallel Adders (1982).
-/
namespace LeanEDA.BitStructureV43
open Backend PrefixLocalV43

structure Options where
  cutLimit : Nat := 32
  workLimit : Nat := 4000000
  nodeLimit : Nat := 50000
  minWidth : Nat := 4
  maxWidth : Nat := 512
  maxChains : Nat := 16
  seedLimit : Nat := 1024
  /-- Search only live NAND logic; exact certificate admission is unchanged. -/
  liveOnly : Bool := false
  /-- New carry-propagating adders are appended after their compressor trees. -/
  preferLateSeeds : Bool := false
  deriving Repr, Inhabited

structure Statistics where
  work : Nat := 0
  cuts : Nat := 0
  halfAdders : Nat := 0
  fullAdders : Nat := 0
  chains : Nat := 0
  recoveredBits : Nat := 0
  exhausted : Bool := false
  deadNandsSkipped : Nat := 0
  seedCandidates : Nat := 0
  seedsVisited : Nat := 0
  seedTruncated : Bool := false
  lateSeeds : Bool := false
  deriving Repr, Inhabited

def Statistics.json (s : Statistics) : Lean.Json := Lean.Json.mkObj [
  ("recovery_work",Lean.toJson s.work),("cuts",Lean.toJson s.cuts),
  ("half_adder_matches",Lean.toJson s.halfAdders),
  ("full_adder_matches",Lean.toJson s.fullAdders),
  ("chains",Lean.toJson s.chains),("recovered_bits",Lean.toJson s.recoveredBits),
  ("exhausted",Lean.toJson s.exhausted),
  ("dead_nands_skipped",Lean.toJson s.deadNandsSkipped),
  ("seed_candidates",Lean.toJson s.seedCandidates),
  ("seeds_visited",Lean.toJson s.seedsVisited),
  ("seed_truncated",Lean.toJson s.seedTruncated),
  ("seed_order",Lean.toJson (if s.lateSeeds then "late-first" else "source-order")),
  ("recognition",Lean.toJson "bounded 2/3-leaf XOR/majority cut truth tables; signed carry links; no names")]

structure Cut where
  pins : List Wire
  /-- Eight repeated rows, with pin zero the least-significant address bit. -/
  table : Nat
  deriving Repr, Inhabited

structure Slice where
  a : Ref
  b : Ref
  cin : Ref
  cout : Ref
  sum : Ref
  deriving Repr, Inhabited, BEq, DecidableEq

structure Chain where
  slices : Array Slice := #[]
  deriving Repr, Inhabited

structure Full where
  inputs : Array Ref
  cout : Ref
  sum : Ref
  deriving Repr, Inhabited

def normalizeRef (nodes : Array Backend.Node) : Nat → Ref → Ref
  | 0, ref => ref
  | fuel+1, ref =>
    if ref.wire == 0 then ⟨if ref.inverted then 1 else 0,false⟩
    else if ref.wire == 1 then ⟨if ref.inverted then 0 else 1,false⟩
    else match nodes[ref.wire]? with
      | some (.nand a b) => if a == b && a < ref.wire then
          normalizeRef nodes fuel ⟨a,!ref.inverted⟩ else ref
      | _ => ref

def canonicalRef (nodes : Array Backend.Node) (ref : Ref) : Ref :=
  normalizeRef nodes (nodes.size+1) ref

/-- Alias normalization is computed once in topological order.  A long chain
of double inversions does not make every later cut redo that traversal. -/
private def canonicalTable (nodes : Array Backend.Node) : Array Ref := Id.run do
  let mut result : Array Ref := #[]
  for (node,wire) in nodes.zipIdx do
    let ref := match node with
      | .const value => ⟨if value then 1 else 0,false⟩
      | .nand a b => if a == b && a < wire then
          let original := result[a]?.getD ⟨a,false⟩
          if original.wire == 0 then ⟨1,false⟩
          else if original.wire == 1 then ⟨0,false⟩
          else original.flip
        else ⟨wire,false⟩
      | _ => ⟨wire,false⟩
    result := result.push ref
  return result

private def canonicalAt (table : Array Ref) (ref : Ref) : Ref :=
  let base := table[ref.wire]?.getD ref
  if !ref.inverted then base
  else if base.wire == 0 then ⟨1,false⟩
  else if base.wire == 1 then ⟨0,false⟩
  else base.flip

private def mergedPins (a b : List Wire) : List Wire :=
  (a ++ b).mergeSort (· ≤ ·) |>.eraseDups

private def rebase (cut : Cut) (pins : List Wire) (row : Nat) : Bool :=
  let address := (cut.pins.zipIdx).foldl (fun value (pin,bit) =>
    match pins.idxOf? pin with
    | some index => if row.testBit index then value + 2^bit else value
    | none => value) 0
  cut.table.testBit address

private def nandTable (a b : Cut) (pins : List Wire) : Nat :=
  (List.range 8).foldl (fun result row =>
    if !(rebase a pins row && rebase b pins row) then result + 2^row else result) 0

/-- Cut bounds are shared across the whole graph. Partial enumeration is
usable for proposing candidates, but never authorizes a replacement. -/
def enumerate (source : Backend.Circuit) (options : Options) :
    Array (Array Cut) × Statistics := Id.run do
  let mut all : Array (Array Cut) := #[]
  let mut stats : Statistics := {}
  let live := if options.liveOnly then Backend.liveNodes source else #[]
  if source.nodes.size > options.nodeLimit then
    return (#[],{stats with exhausted := true})
  for (node,wire) in source.nodes.zipIdx do
    if stats.work ≥ options.workLimit then
      return (all,{stats with exhausted := true})
    if options.liveOnly && !(live[wire]?.getD false) then
      if let .nand _ _ := node then
        -- Retain the literal wire as a legal boundary. No fabricated Boolean
        -- value or cut is introduced for an ignored cone.
        all := all.push #[⟨[wire],170⟩]
        stats := {stats with
          deadNandsSkipped := stats.deadNandsSkipped+1,
          cuts := stats.cuts+1,work := stats.work+1}
        continue
    let mut cuts : Array Cut := #[]
    match node with
    | .const value => cuts := #[⟨[],if value then 255 else 0⟩]
    | .input .. | .state .. => pure ()
    | .nand a b =>
      let ac := all[a]?.getD #[]
      let bc := all[b]?.getD #[]
      let mut seen : Std.HashSet (List Wire) := {}
      for left in ac do
        for right in bc do
          if stats.work ≥ options.workLimit then break
          stats := {stats with work := stats.work+1}
          let pins := mergedPins left.pins right.pins
          if pins.length > 3 || seen.contains pins then continue
          seen := seen.insert pins
          if cuts.size < options.cutLimit then
            if stats.work+8*pins.length+1 > options.workLimit then
              return (all,{stats with exhausted := true})
            cuts := cuts.push ⟨pins,nandTable left right pins⟩
            stats := {stats with work := stats.work+8*pins.length+1}
    -- Unit cuts are retained even when the nontrivial-cut quota is full.
    cuts := cuts.push ⟨[wire],170⟩
    if stats.work ≥ options.workLimit then return (all,{stats with exhausted := true})
    stats := {stats with cuts := stats.cuts+cuts.size,work := stats.work+1}
    all := all.push cuts
  return (all,stats)

private def expectedMajority (phase : Nat) : Nat :=
  (List.range 8).foldl (fun result row =>
    let a := row.testBit 0 ^^ phase.testBit 0
    let b := row.testBit 1 ^^ phase.testBit 1
    let c := row.testBit 2 ^^ phase.testBit 2
    if (a && b) || (a && c) || (b && c) then result + 2^row else result) 0

private def expectedAnd (phase : Nat) : Nat :=
  (List.range 8).foldl (fun result row =>
    let a := row.testBit 0 ^^ phase.testBit 0
    let b := row.testBit 1 ^^ phase.testBit 1
    if a && b then result + 2^row else result) 0

private def phaseParity (phase width : Nat) : Bool :=
  (List.range width).foldl (fun bit i => bit ^^ phase.testBit i) false

def matchCells (source : Backend.Circuit) (cuts : Array (Array Cut)) (workLimit : Nat) :
    Array Slice × Array Full × Nat × Bool := Id.run do
  if cuts.isEmpty then return (#[],#[],0,false)
  if source.nodes.size > workLimit then return (#[],#[],0,true)
  let normalized := canonicalTable source.nodes
  let mut work := source.nodes.size
  let mut parity : Std.HashMap (List Wire) Ref := {}
  for (choices,wire) in cuts.zipIdx do
    for cut in choices do
      if work ≥ workLimit then return (#[],#[],work,true)
      work := work+1
      if cut.pins.length == 2 && (cut.table == 102 || cut.table == 153) then
        if !parity.contains cut.pins then
          parity := parity.insert cut.pins ⟨wire,cut.table == 153⟩
      if cut.pins.length == 3 && (cut.table == 150 || cut.table == 105) then
        if !parity.contains cut.pins then
          parity := parity.insert cut.pins ⟨wire,cut.table == 105⟩
  let mut halves : Array Slice := #[]
  let mut fulls : Array Full := #[]
  let mut seen : Std.HashSet (List Ref) := {}
  for (choices,wire) in cuts.zipIdx do
    for cut in choices do
      if work ≥ workLimit then return (halves,fulls,work,true)
      work := work+1
      let some xorRoot := parity[cut.pins]? | continue
      if cut.pins.length != 2 && cut.pins.length != 3 then continue
      for phase in [:2^cut.pins.length] do
        let expected := if cut.pins.length == 2 then expectedAnd phase else expectedMajority phase
        for inverted in [false,true] do
          if work+8 > workLimit then return (halves,fulls,work,true)
          work := work+8
          let actual := if inverted then 255-cut.table else cut.table
          if actual != expected then continue
          let refs := (cut.pins.zipIdx).map (fun (pin,index) =>
            canonicalAt normalized ⟨pin,phase.testBit index⟩)
          let cout := canonicalAt normalized ⟨wire,inverted⟩
          let sum := canonicalAt normalized
            {xorRoot with inverted := xorRoot.inverted ^^ phaseParity phase cut.pins.length}
          if refs.any (fun ref => ref.wire == cout.wire) then continue
          let key := cout :: refs
          if seen.contains key then continue
          seen := seen.insert key
          if cut.pins.length == 2 then
            halves := halves.push ⟨refs[0]!,refs[1]!,⟨0,false⟩,cout,sum⟩
          else fulls := fulls.push ⟨refs.toArray,cout,sum⟩
  return (halves,fulls,work,false)

private def fullSlice? (full : Full) (carry : Ref) : Option Slice := do
  let index ← full.inputs.toList.idxOf? carry
  let rest := (full.inputs.toList.zipIdx.filter (fun pair => pair.2 != index)).map Prod.fst
  if rest.length != 2 then none
  else some ⟨rest[0]!,rest[1]!,carry,full.cout,full.sum⟩

private def extend (next : Std.HashMap Ref (Array Full)) (options : Options)
    (seed : Slice) (workLimit : Nat) : Chain × Nat × Bool := Id.run do
  let mut slices := #[seed]
  let mut work := 0
  let mut used : Std.HashSet Wire := ({} : Std.HashSet Wire).insert seed.cout.wire
  let mut carry := seed.cout
  for _ in [:options.maxWidth-1] do
    if work ≥ workLimit then return (⟨slices⟩,work,true)
    work := work+1
    let choices := next[carry]?.getD #[]
    let mut chosen : Option Slice := none
    for full in choices do
      if work ≥ workLimit then return (⟨slices⟩,work,true)
      work := work+1
      if used.contains full.cout.wire then continue
      if let some slice := fullSlice? full carry then
        match chosen with
        | none => chosen := some slice
        | some old => if slice.cout.wire < old.cout.wire then chosen := some slice
    let some slice := chosen | break
    slices := slices.push slice
    carry := slice.cout
    used := used.insert carry.wire
  return (⟨slices⟩,work,false)

def recover (source : Backend.Circuit) (options : Options := {}) :
    Array Chain × Statistics := Id.run do
  if options.maxWidth == 0 || options.maxWidth < options.minWidth ||
      options.maxChains == 0 || options.seedLimit == 0 then
    return (#[],{})
  let (cuts,initial) := enumerate source options
  let (halves,fulls,matchWork,matchExhausted) := matchCells source cuts (options.workLimit-initial.work)
  let mut stats := {initial with
    halfAdders := halves.size
    fullAdders := fulls.size
    work := initial.work+matchWork
    exhausted := initial.exhausted || matchExhausted}
  let mut next : Std.HashMap Ref (Array Full) := {}
  for full in fulls do
    if stats.work+4 > options.workLimit then return (#[],{stats with exhausted := true})
    stats := {stats with work := stats.work+4}
    for ref in full.inputs do
      next := next.insert ref ((next[ref]?.getD #[]).push full)
  let mut seeds := halves
  -- Missing/truncated first bits still permit recovery of an internal chain
  -- under an arbitrary initial carry. No initial-zero assumption is made.
  for full in fulls do
    if stats.work+4 > options.workLimit then return (#[],{stats with exhausted := true})
    stats := {stats with work := stats.work+4}
    for cin in full.inputs do
      if let some slice := fullSlice? full cin then seeds := seeds.push slice
  let mut proposed : Array Chain := #[]
  let ordered := if options.preferLateSeeds then seeds.reverse else seeds
  stats := {stats with
    seedCandidates := seeds.size,seedTruncated := seeds.size > options.seedLimit,
    lateSeeds := options.preferLateSeeds}
  for seed in ordered[:min ordered.size options.seedLimit] do
    if stats.work ≥ options.workLimit then
      stats := {stats with exhausted := true}
      break
    let (chain,used,exhausted) := extend next options seed (options.workLimit-stats.work)
    stats := {stats with
      work := stats.work+used,seedsVisited := stats.seedsVisited+1,
      exhausted := stats.exhausted || exhausted}
    if chain.slices.size ≥ options.minWidth then proposed := proposed.push chain
  let sorted := proposed.toList.mergeSort (fun a b => a.slices.size ≥ b.slices.size)
  let mut selected : Array Chain := #[]
  let mut used : Std.HashSet Wire := {}
  for chain in sorted do
    if selected.size ≥ options.maxChains then break
    if chain.slices.any (fun slice => used.contains slice.cout.wire) then continue
    selected := selected.push chain
    for slice in chain.slices do used := used.insert slice.cout.wire
  stats := {stats with
    chains := selected.size
    recoveredBits := selected.foldl (fun count chain => count+chain.slices.size) 0}
  return (selected,stats)

end LeanEDA.BitStructureV43
