import LeanEDA.LoweringVerified
import LeanEDA.AigProofs

/-! Checked Word-IR lowering and observational certificates for theorem rewrites.
The original graph remains a grows. A replayed source expression must match the
actual original bus, and the replacement is lowered by the already proved engine.
All semantic fields quantify arbitrary actual input/state arrays. -/
namespace LeanEDA.RewriteCertificate
open Backend Synth DagProofs BackendWordProofs BackendBusProofs LoweringProofs
open LoweringCacheProofs Aig

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

deriving instance DecidableEq for Backend.Node

instance (bound : Nat) (wires : List Wire) : Decidable (Bounded bound wires) := by
  unfold Bounded
  infer_instance

def inputsPresentCheck (bindings : Std.HashMap String Bus) : WordIR.Expr width → Bool
  | .input _ name => bindings[name]?.isSome
  | .ref .. | .const .. => true
  | .unary _ a | .resize _ a | .reduce _ a | .extract _ a => inputsPresentCheck bindings a
  | .binary _ a b | .shift _ _ a b | .compare _ _ a b | .concat a b =>
    inputsPresentCheck bindings a && inputsPresentCheck bindings b
  | .mux c a b => inputsPresentCheck bindings c &&
    inputsPresentCheck bindings a && inputsPresentCheck bindings b

theorem inputsPresentCheck_sound (bindings : Std.HashMap String Bus)
    (expr : WordIR.Expr width) (checked : inputsPresentCheck bindings expr = true) :
    InputsPresent bindings expr := by
  induction expr <;>
    simp_all only [inputsPresentCheck,InputsPresent,Bool.and_eq_true,Option.isSome_iff_exists,true_and,and_true,true_implies]


structure Prepared where
  words : Array WordIR.Word
  bindings : Std.HashMap String Bus
  builder : Builder
  good : Good builder
  bounds : BoundBindings builder bindings
  topological : WordDagSemantics.Topological words
  inputs : TableInputsPresent bindings words

def prepare (ctx : Synth.Context) : Except String Prepared := do
  if zero : ctx.builder.circuit.nodes[0]? = some (.const false) then
    if one : ctx.builder.circuit.nodes[1]? = some (.const true) then
      if topo : NetlistReadback.topologyOK ctx.builder.circuit.nodes = true then
        if sharing : ∀ entry ∈ ctx.builder.sharing.toList,
            ctx.builder.circuit.nodes[entry.2]? = some (.nand entry.1.1 entry.1.2) then
          if bounds : ∀ entry ∈ ctx.values.toList,
              ∀ wire ∈ entry.2.bits.toList, wire < ctx.builder.circuit.nodes.size then
            if words : WordDagSemantics.checkTopological ctx.words = true then
              if inputs : ctx.words.toList.all
                  (fun word => inputsPresentCheck ctx.values word.expr) = true then
                return {
                  words := ctx.words,bindings := ctx.values,builder := ctx.builder,
                  good := ⟨zero,one,NetlistReadback.topologyOK_sound topo,by
                    intro key wire found
                    exact sharing (key,wire) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr found)⟩,
                  bounds := by
                    intro name bus found
                    exact bounds (name,bus) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr found),
                  topological := WordDagSemantics.checkTopological_sound ctx.words words,
                  inputs := by
                    intro id word found
                    apply inputsPresentCheck_sound
                    exact (List.all_eq_true.mp inputs) word (by
                      exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? found)) }
              else throw "word rewrite certificate: unresolved named input"
            else throw "word rewrite certificate: cyclic/forward Word reference"
          else throw "word rewrite certificate: out-of-range binding"
        else throw "word rewrite certificate: invalid structural-hash entry"
      else throw "word rewrite certificate: non-topological graph"
    else throw "word rewrite certificate: missing constant one"
  else throw "word rewrite certificate: missing constant zero"

def Prepared.context (ready : Prepared) : Synth.Context :=
  coldContext ready.words ready.bindings ready.builder

structure LoweredBus (ready : Prepared) (expr : WordIR.Expr width) where
  bus : Bus
  after : Synth.Context
  run : Synth.lowerWord expr ready.context = .ok (bus,after)
  good : Good after.builder
  grows : Prefix ready.builder.circuit.nodes after.builder.circuit.nodes
  width_eq : bus.width = width
  bounds : Bounded after.builder.circuit.nodes.size bus.bits.toList
  correct : ∀ inputs states,
    busWord width bus (arrayValues (Backend.evaluate after.builder.circuit inputs states)) =
      expr.eval (bindingEnv inputs states ready.context)
        (WordDagSemantics.wordRefs (bindingEnv inputs states ready.context) ready.words)

def lower (ready : Prepared) (expr : WordIR.Expr width) : Except String (LoweredBus ready expr) :=
  if present : inputsPresentCheck ready.bindings expr = true then
    match run : Synth.lowerWord expr ready.context with
    | .error message => .error message
    | .ok (bus,after) =>
      let proven := lowerWord_all_ops_refines ready.words ready.bindings ready.builder
        ready.good ready.bounds ready.topological ready.inputs expr
        (inputsPresentCheck_sound _ _ present) run
      .ok {
        bus,after,run,
        good := (proven #[] #[]).inv.cache.builder,
        grows := (proven #[] #[]).grows.graph,
        width_eq := (proven #[] #[]).denotes.width_eq,
        bounds := (proven #[] #[]).denotes.bounds,
        correct := fun inputs states => (proven inputs states).denotes.correct }
  else .error "word rewrite certificate: replacement has unresolved named input"

def Prepared.withBuilder (ready : Prepared) (builder : Builder)
    (good : Good builder) (grows : Prefix ready.builder.circuit.nodes builder.circuit.nodes) : Prepared :=
  {ready with
    builder := builder
    good := good
    bounds := by
      intro name bus found
      exact Bounded.mono grows.size_le (ready.bounds name bus found)}

theorem bindingEnv_prefix (ready : Prepared) (builder : Builder) (good : Good builder)
    (grows : Prefix ready.builder.circuit.nodes builder.circuit.nodes)
    (inputs states : Array Bool) :
    bindingEnv inputs states (ready.withBuilder builder good grows).context =
      bindingEnv inputs states ready.context := by
  funext width name
  simp only [bindingEnv,Prepared.context,coldContext,Prepared.withBuilder]
  cases found : ready.bindings[name]? with
  | none => rfl
  | some bus =>
    exact busWord_evaluate_prefix _ _ inputs states grows width bus
      (ready.bounds name bus found)

/-- A concrete bus replacement. The unoptimized expression is independently
replayed and its real wire vector must equal the source bus. -/
structure Replacement (ready : Prepared) (old : Bus) where
  bus : Bus
  builder : Builder
  good : Good builder
  grows : Prefix ready.builder.circuit.nodes builder.circuit.nodes
  width_eq : bus.width = old.width
  bounds : Bounded builder.circuit.nodes.size bus.bits.toList
  correct : ∀ inputs states,
    busWord old.width bus (arrayValues (Backend.evaluate builder.circuit inputs states)) =
      busWord old.width old (arrayValues (Backend.evaluate ready.builder.circuit inputs states))

/-- This bridge accepts only a kernel-proved Word equality, not a caller's
unverified truth claim or finite simulation sample. -/
def replace (ready : Prepared) (old : Bus)
    (before after : WordIR.Expr old.width)
    (equivalent : ∀ env refs,
      LoweringCacheProofs.RefsConsistent ready.words env refs →
      after.eval env refs = before.eval env refs) :
    Except String (Replacement ready old) := do
  if oldBounds : Bounded ready.builder.circuit.nodes.size old.bits.toList then
    let replay ← lower ready before
    if same : replay.bus.bits = old.bits then
      let next := ready.withBuilder replay.after.builder replay.good replay.grows
      let changed ← lower next after
      return {
        bus := changed.bus,builder := changed.after.builder,good := changed.good,
        grows := replay.grows.trans changed.grows,
        width_eq := changed.width_eq,bounds := changed.bounds,
        correct := by
          intro inputs states
          rw [changed.correct]
          rw [show bindingEnv inputs states next.context = bindingEnv inputs states ready.context from
            bindingEnv_prefix ready replay.after.builder replay.good replay.grows inputs states]
          change after.eval (bindingEnv inputs states ready.context)
            (WordDagSemantics.wordRefs (bindingEnv inputs states ready.context) ready.words) = _
          rw [equivalent _ _ (WordDagSemantics.wordRefs_consistent _ ready.words ready.topological)]
          rw [← replay.correct]
          calc
            busWord old.width replay.bus (arrayValues (Backend.evaluate replay.after.builder.circuit inputs states)) =
                busWord old.width old (arrayValues (Backend.evaluate replay.after.builder.circuit inputs states)) := by
              simp only [busWord,same]
            _ = busWord old.width old (arrayValues (Backend.evaluate ready.builder.circuit inputs states)) :=
              busWord_evaluate_prefix _ _ inputs states replay.grows old.width old oldBounds }
    else throw "word rewrite certificate: source expression does not replay to the actual original bus"
  else throw "word rewrite certificate: out-of-range original bus"

theorem bus_get_member (bus : Bus) (index : Fin bus.width) :
    bus.get index ∈ bus.bits.toList := by
  apply Array.mem_toList_iff.mpr
  apply Array.mem_of_getElem? (i := index.val)
  simp [Bus.bits,Bus.get,index.isLt]

theorem busWord_bit (bus : Bus) (values : Wire → Bool) (index : Fin bus.width) :
    (busWord bus.width bus values).getLsbD index.val = values (bus.get index) := by
  rw [busWord_getLsbD]
  simp [index.isLt,Bus.bits,Bus.get,List.getD_eq_getElem?_getD]

theorem busWord_bit_of_width (width : Nat) (bus : Bus) (same : bus.width = width)
    (values : Wire → Bool) (index : Fin width) :
    (busWord width bus values).getLsbD index.val =
      values (bus.get (Fin.cast same.symm index)) := by
  subst width
  exact busWord_bit bus values index

theorem Replacement.bit_correct {ready : Prepared} {old : Bus}
    (replacement : Replacement ready old) (index : Fin old.width)
    (inputs states : Array Bool) :
    arrayValues (Backend.evaluate replacement.builder.circuit inputs states)
        (replacement.bus.get (Fin.cast replacement.width_eq.symm index)) =
      arrayValues (Backend.evaluate ready.builder.circuit inputs states) (old.get index) := by
  have equality := congrArg (fun value : BitVec old.width => value.getLsbD index.val)
    (replacement.correct inputs states)
  dsimp only at equality
  rw [busWord_bit_of_width _ _ replacement.width_eq _ index,busWord_bit old _ index] at equality
  exact equality

def readImage (image : Std.HashMap Wire Wire) (wire : Wire) : Wire :=
  image[wire]?.getD wire

structure Image (source target : Backend.Circuit) where
  mapping : Std.HashMap Wire Wire := {}
  bounds : ∀ wire, wire < source.nodes.size → readImage mapping wire < target.nodes.size
  correct : ∀ inputs states wire, wire < source.nodes.size →
    arrayValues (Backend.evaluate target inputs states) (readImage mapping wire) =
      arrayValues (Backend.evaluate source inputs states) wire

def Image.refl (source : Backend.Circuit) : Image source source :=
  ⟨{},by simp [readImage],by simp [readImage]⟩

def Image.grow {source target : Backend.Circuit} (image : Image source target)
    (next : Backend.Circuit) (grows : Prefix target.nodes next.nodes) : Image source next :=
  {mapping := image.mapping,
   bounds := fun wire h => Nat.lt_of_lt_of_le (image.bounds wire h) grows.size_le,
   correct := by
     intro inputs states wire h
     rw [evaluate_prefix _ _ inputs states grows _ (image.bounds wire h)]
     exact image.correct inputs states wire h}

def Image.insert {source target : Backend.Circuit} (image : Image source target)
    (old new : Wire) (bound : new < target.nodes.size)
    (correct : ∀ inputs states,
      arrayValues (Backend.evaluate target inputs states) new =
        arrayValues (Backend.evaluate source inputs states) old) : Image source target :=
  {mapping := image.mapping.insert old new,
   bounds := by
     intro wire h
     by_cases same : old = wire
     · subst wire; simpa [readImage] using bound
     · simpa [readImage,Std.HashMap.getElem?_insert,same] using image.bounds wire h,
   correct := by
     intro inputs states wire h
     by_cases same : old = wire
     · subst wire; simpa [readImage] using correct inputs states
     · simpa [readImage,Std.HashMap.getElem?_insert,same] using image.correct inputs states wire h}

/-- Only combinational source slots are redirected. PI/state/constant identity
and interface scan positions stay literal even when a rewritten value equals a leaf. -/
def Image.patch {source target : Backend.Circuit} (image : Image source target)
    (old new : Wire) (bound : new < target.nodes.size)
    (correct : ∀ inputs states,
      arrayValues (Backend.evaluate target inputs states) new =
        arrayValues (Backend.evaluate source inputs states) old) : Image source target :=
  match source.nodes[old]? with
  | some (.nand _ _) => image.insert old new bound correct
  | _ => image

def Image.replaceBus {source : Backend.Circuit} {ready : Prepared} {old : Bus}
    (image : Image source ready.builder.circuit)
    (sourcePrefix : Prefix source.nodes ready.builder.circuit.nodes)
    (oldBound : Bounded source.nodes.size old.bits.toList)
    (replacement : Replacement ready old) : Image source replacement.builder.circuit :=
  (List.finRange old.width).foldl (fun image index =>
    image.patch (old.get index)
      (replacement.bus.get (Fin.cast replacement.width_eq.symm index))
      (replacement.bounds _ (bus_get_member _ _)) (by
        intro inputs states
        rw [replacement.bit_correct index inputs states]
        exact evaluate_prefix _ _ inputs states sourcePrefix _
          (oldBound _ (bus_get_member _ _))))
    (image.grow replacement.builder.circuit replacement.grows)

/-- State of a linear, proof-carrying fanout rebuild. The original graph and
all admitted replacements stay as a prefix; only NANDs with changed fanins
need another structural-hash lookup. Explicit replacement roots retain their
chosen implementation. No input or state leaf is allocated by this pass. -/
structure FanoutState (source origin : Backend.Circuit) where
  builder : Builder
  good : Good builder
  grows : Prefix origin.nodes builder.circuit.nodes
  image : Image source builder.circuit
  visited : Nat := 0
  rebuilt : Nat := 0
  exhausted : Bool := false

theorem prefix_topological {before after : Array Backend.Node}
    (grows : Prefix before after) (ordered : Topological after) : Topological before := by
  intro wire a b found
  apply ordered wire a b
  rw [grows.lookup wire (lookup_bound found),found]

/-- Actual NAND reconstruction, with the old equation interpreted through the
already proved wire image. This propagates an internal Word replacement into
its old fanouts without assuming a Boolean truth table or a caller's claim. -/
def propagateStep {source origin : Backend.Circuit} (ordered : Topological source.nodes)
    (state : FanoutState source origin) (wire : Wire) : Except String (FanoutState source origin) := do
  let state := {state with visited := state.visited+1}
  match found : source.nodes[wire]? with
  | some (.nand a b) =>
    if readImage state.image.mapping wire != wire then return state
    let left := readImage state.image.mapping a
    let right := readImage state.image.mapping b
    if left == a && right == b then return state
    let wireBound := lookup_bound found
    let children := ordered wire a b found
    let aBound := Nat.lt_trans children.1 wireBound
    let bBound := Nat.lt_trans children.2 wireBound
    match run : Backend.nand left right state.builder with
    | .error message => throw message
    | .ok (out,builder) =>
      let emitted := nand_correct state.good (state.image.bounds a aBound)
        (state.image.bounds b bBound) run
      let image := state.image.grow builder.circuit emitted.grows
      return {
        builder := builder
        good := emitted.good
        grows := state.grows.trans emitted.grows
        image := image.insert wire out emitted.bound (by
          intro inputs states
          have gate := emitted.correct _ (evaluate_realizes builder.circuit inputs states emitted.good.topological)
          change arrayValues (Backend.evaluate builder.circuit inputs states) out =
            !(arrayValues (Backend.evaluate builder.circuit inputs states) (readImage image.mapping a) &&
              arrayValues (Backend.evaluate builder.circuit inputs states) (readImage image.mapping b)) at gate
          rw [image.correct inputs states a aBound,image.correct inputs states b bBound] at gate
          exact gate.trans ((evaluate_realizes source inputs states ordered) wire (.nand a b) found).symm)
        visited := state.visited
        rebuilt := state.rebuilt+1
        exhausted := state.exhausted }
  | _ => return state

/-- A bounded, single topological pass over the original NAND graph. Every
partial result is already semantically sound; budget exhaustion merely stops
propagating remaining fanouts. `visited` is a separate graph-work counter. -/
def propagate {source : Backend.Circuit} (ready : Prepared)
    (sourcePrefix : Prefix source.nodes ready.builder.circuit.nodes)
    (image : Image source ready.builder.circuit) (workLimit : Nat := 1000000) :
    Except String (FanoutState source ready.builder.circuit) := do
  let ordered := prefix_topological sourcePrefix ready.good.topological
  let mut state : FanoutState source ready.builder.circuit := {
    builder := ready.builder
    good := ready.good
    grows := Prefix.refl _
    image := image }
  for wire in [0:source.nodes.size] do
    if state.visited >= workLimit then return {state with exhausted := true}
    state ← propagateStep ordered state wire
  return state

def Image.toArray {source target : Backend.Circuit} (image : Image source target) : Array Wire :=
  (Array.range source.nodes.size).map (readImage image.mapping)

theorem Image.toArray_at {source target : Backend.Circuit} (image : Image source target)
    (wire : Wire) (bound : wire < source.nodes.size) :
    imageAt image.toArray wire = readImage image.mapping wire := by
  simp [Image.toArray,imageAt,bound]

structure Certified (source : Backend.Circuit) where
  circuit : Backend.Circuit
  image : Array Wire
  shape : circuit = rewire source circuit.nodes image
  rootsBound : ∀ wire ∈ Backend.liveRoots source, wire < source.nodes.size
  correct : ∀ inputs states wire, wire < source.nodes.size →
    arrayValues (Backend.evaluate circuit inputs states) (imageAt image wire) =
      arrayValues (Backend.evaluate source inputs states) wire

def certify {source target : Backend.Circuit} (image : Image source target) :
    Except String (Certified source) := do
  let circuit := rewire source target.nodes image.toArray
  Backend.check circuit
  if roots : ∀ wire ∈ Backend.liveRoots source, wire < source.nodes.size then
    return {
      circuit := circuit
      image := image.toArray
      shape := rfl
      rootsBound := roots
      correct := by
        intro inputs states wire bound
        rw [image.toArray_at wire bound]
        exact image.correct inputs states wire bound}
  else throw "word rewrite certificate: invalid source observable root"

theorem Certified.evaluate_eq {source : Backend.Circuit} (cert : Certified source)
    (inputs states : Array Bool) (wire : Wire) (bound : wire < source.nodes.size) :
    arrayValues (Backend.evaluate cert.circuit inputs states) (imageAt cert.image wire) =
      arrayValues (Backend.evaluate source inputs states) wire := cert.correct inputs states wire bound

end LeanEDA.RewriteCertificate
