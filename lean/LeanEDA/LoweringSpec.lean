import LeanEDA.LoweringCacheProofs
import LeanEDA.BusStructuralProofs

/-!
# Compositional correctness of the production Word IR lowering engine

The recursive theorem uses a frozen normalized word table and correctly bound
named inputs. The actual `Synth.resolve` takes its total cached-input path.
Primitive contracts are explicit parameters; concrete proved feature sets are
instantiated separately, so an unproved arithmetic primitive is never assumed
silently.
-/
namespace LeanEDA.LoweringProofs
open Backend Synth DagProofs BackendWordProofs BackendBusProofs
open LoweringCacheProofs BusStructuralProofs

structure Features where
  unary : WordIR.UnaryOp → Bool
  binary : WordIR.BinOp → Bool
  compare : WordIR.Compare → Bool → Bool
  reduce : WordIR.Reduction → Bool
  shift : Bool → Bool → Bool

def Supported (features : Features) (bindings : Std.HashMap String Bus) :
    WordIR.Expr width → Prop
  | .input _ name => ∃ bus, bindings[name]? = some bus
  | .ref _ _ | .const _ => True
  | .unary op a => features.unary op = true ∧ Supported features bindings a
  | .binary op a b => features.binary op = true ∧ Supported features bindings a ∧ Supported features bindings b
  | .resize _ a | .extract _ a => Supported features bindings a
  | .mux c a b => Supported features bindings c ∧ Supported features bindings a ∧ Supported features bindings b
  | .shift left arithmetic a amount => features.shift left arithmetic = true ∧
      Supported features bindings a ∧ Supported features bindings amount
  | .compare op signed a b => features.compare op signed = true ∧
      Supported features bindings a ∧ Supported features bindings b
  | .reduce op a => features.reduce op = true ∧ Supported features bindings a
  | .concat hi lo => Supported features bindings hi ∧ Supported features bindings lo

def TableSupported (features : Features) (bindings : Std.HashMap String Bus)
    (words : Array WordIR.Word) : Prop :=
  ∀ (id : Nat) (node : WordIR.Word), words[id]? = some node → Supported features bindings node.expr

abbrev zeroEnv : InputEnv := fun _ _ => 0

def unaryValue (op : WordIR.UnaryOp) (a : BitVec width) : BitVec width :=
  (WordIR.Expr.unary op (.const a)).eval zeroEnv

def binaryValue (op : WordIR.BinOp) (a b : BitVec width) : BitVec width :=
  (WordIR.Expr.binary op (.const a) (.const b)).eval zeroEnv

def compareValue (op : WordIR.Compare) (signed : Bool) (a b : BitVec width) : BitVec 1 :=
  (WordIR.Expr.compare op signed (.const a) (.const b)).eval zeroEnv

def reduceValue (op : WordIR.Reduction) (a : BitVec width) : BitVec 1 :=
  (WordIR.Expr.reduce op (.const a)).eval zeroEnv

def shiftValue (left arithmetic : Bool) (a : BitVec width) (b : BitVec amountWidth) : BitVec width :=
  (WordIR.Expr.shift left arithmetic (.const a) (.const b)).eval zeroEnv

/-- A contract concerns an actual production primitive and every graph valuation.
Its Boolean feature predicate records exactly which instances have been proved. -/
structure PrimitiveRules (features : Features) : Prop where
  unary : ∀ op, features.unary op = true → ∀ (width : Nat) (a : Bus)
    {before after : Builder} {out : Bus},
    Good before → a.width = width → Bounded before.circuit.nodes.size a.bits.toList →
    compileUnary op width a before = .ok (out, after) →
    BusEmission before after out width (fun values => unaryValue op (busWord width a values))
  binary : ∀ op, features.binary op = true → ∀ (width : Nat) (a b : Bus)
    {before after : Builder} {out : Bus},
    Good before → a.width = width → b.width = width →
    Bounded before.circuit.nodes.size a.bits.toList →
    Bounded before.circuit.nodes.size b.bits.toList →
    compileBinary op a b before = .ok (out, after) →
    BusEmission before after out width (fun values => binaryValue op (busWord width a values) (busWord width b values))
  compare : ∀ op signed, features.compare op signed = true → ∀ (width : Nat) (a b : Bus)
    {before after : Builder} {out : Bus},
    Good before → a.width = width → b.width = width →
    Bounded before.circuit.nodes.size a.bits.toList →
    Bounded before.circuit.nodes.size b.bits.toList →
    compileCompare op signed a b before = .ok (out, after) →
    BusEmission before after out 1 (fun values => compareValue op signed (busWord width a values) (busWord width b values))
  reduce : ∀ op, features.reduce op = true → ∀ (width : Nat) (a : Bus)
    {before after : Builder} {out : Bus},
    Good before → a.width = width → Bounded before.circuit.nodes.size a.bits.toList →
    compileReduce op a before = .ok (out, after) →
    BusEmission before after out 1 (fun values => reduceValue op (busWord width a values))
  shift : ∀ left arithmetic, features.shift left arithmetic = true → ∀ (width amountWidth : Nat) (a b : Bus)
    {before after : Builder} {out : Bus},
    Good before → a.width = width → b.width = amountWidth →
    Bounded before.circuit.nodes.size a.bits.toList →
    Bounded before.circuit.nodes.size b.bits.toList →
    compileShift left arithmetic a b before = .ok (out, after) →
    BusEmission before after out width (fun values => shiftValue left arithmetic (busWord width a values) (busWord amountWidth b values))

structure StateInv (words : Array WordIR.Word) (bindings : Std.HashMap String Bus)
    (inputs states : Array Bool) (env : InputEnv) (refs : RefEnv) (ctx : Context) : Prop where
  words_eq : ctx.words = words
  values_eq : ctx.values = bindings
  cache : CacheGood inputs states env refs ctx
  bindings : ∀ name bus, bindings[name]? = some bus →
    BusDenotes inputs states ctx bus.width bus (env bus.width name)

structure Lowered (words : Array WordIR.Word) (bindings : Std.HashMap String Bus)
    (inputs states : Array Bool) (env : InputEnv) (refs : RefEnv)
    (before after : Context) (width : Nat) (out : Bus) (value : BitVec width) : Prop where
  inv : StateInv words bindings inputs states env refs after
  grows : ContextPrefix before after
  denotes : BusDenotes inputs states after width out value

variable {words : Array WordIR.Word} {bindings : Std.HashMap String Bus}
variable {inputs states : Array Bool} {env : InputEnv} {refs : RefEnv}

 theorem StateInv.withBuilder {before : Context} (h : StateInv words bindings inputs states env refs before)
    (builder : Builder) (hg : Good builder) (hp : Prefix before.builder.circuit.nodes builder.circuit.nodes) :
    StateInv words bindings inputs states env refs {before with builder := builder} := by
  have p := ContextPrefix.withBuilder before builder hp
  exact ⟨h.words_eq, h.values_eq, h.cache.of_prefix p hg rfl,
    fun name bus hb => (h.bindings name bus hb).of_prefix p⟩

 theorem StateInv.insert {before : Context} (h : StateInv words bindings inputs states env refs before)
    (id : Nat) (node : WordIR.Word) (bus : Bus) (hn : before.words[id]? = some node)
    (hv : BusDenotes inputs states before node.width bus (node.expr.eval env refs)) :
    StateInv words bindings inputs states env refs {before with lowered := before.lowered.insert id bus} := by
  exact ⟨h.words_eq, h.values_eq, h.cache.insert id node bus hn hv,
    fun name old hb => (h.bindings name old hb).of_prefix (ContextPrefix.withLowered _ _)⟩

 theorem Lowered.pure {ctx : Context} (h : StateInv words bindings inputs states env refs ctx)
    {width : Nat} {bus : Bus} {value : BitVec width}
    (hb : BusDenotes inputs states ctx width bus value) :
    Lowered words bindings inputs states env refs ctx ctx width bus value :=
  ⟨h, ContextPrefix.refl _, hb⟩

 theorem Lowered.before {first before after : Context} {width : Nat} {bus : Bus} {value : BitVec width}
    (h : Lowered words bindings inputs states env refs before after width bus value)
    (p : ContextPrefix first before) :
    Lowered words bindings inputs states env refs first after width bus value :=
  ⟨h.inv, p.trans h.grows, h.denotes⟩

 theorem Lowered.congr {before after : Context} {width : Nat} {bus : Bus} {a b : BitVec width}
    (h : Lowered words bindings inputs states env refs before after width bus a) (he : a = b) :
    Lowered words bindings inputs states env refs before after width bus b := by
  cases he
  exact h

 theorem bind_success (f : S α) (g : α → S β) {before after : Context} {out : β}
    (run : (f >>= g) before = .ok (out, after)) :
    ∃ value mid, f before = .ok (value, mid) ∧ g value mid = .ok (out, after) := by
  rw [state_bind_run] at run
  cases hf : f before with
  | error error => simp [hf] at run
  | ok result =>
    rcases result with ⟨value,mid⟩
    exact ⟨value,mid,rfl,by simpa only [hf] using run⟩

 theorem map_success (f : α → β) (action : S α) {before after : Context} {out : β}
    (run : (f <$> action) before = .ok (out, after)) :
    ∃ value, action before = .ok (value, after) ∧ out = f value := by
  rw [state_map_run] at run
  cases ha : action before with
  | error error => simp [ha] at run
  | ok result =>
    rcases result with ⟨value,mid⟩
    simp only [ha,Except.ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨value,rfl,rfl⟩

 theorem liftBuild_success (action : Build α) {before after : Context} {out : α}
    (run : liftBuild action before = .ok (out,after)) :
    ∃ builder, action before.builder = .ok (out,builder) ∧ after = {before with builder := builder} := by
  rw [liftBuild_run] at run
  cases hr : action before.builder with
  | error error => simp [hr] at run
  | ok result =>
    rcases result with ⟨value,builder⟩
    simp only [hr,Except.ok.injEq,Prod.mk.injEq] at run
    obtain ⟨rfl,rfl⟩ := run
    exact ⟨builder,rfl,rfl⟩

 theorem resolve_hit {ctx : Context} {name : String} {bus : Bus}
    (h : ctx.values[name]? = some bus) : resolve name ctx = .ok (bus,ctx) := by
  simp [resolve,resolveCached,state_bind_run,state_get_run,h,state_pure_run]

 theorem lifted_emission {before : Context} {builder : Builder} {out : Bus} {width : Nat}
    {meaning : (Wire → Bool) → BitVec width}
    (h : StateInv words bindings inputs states env refs before)
    (hp : BusEmission before.builder builder out width meaning) :
    Lowered words bindings inputs states env refs before {before with builder := builder} width out
      (meaning (contextValues inputs states {before with builder := builder})) := by
  exact ⟨h.withBuilder builder hp.good hp.grows,
    ContextPrefix.withBuilder _ _ hp.grows,
    ⟨hp.width_eq,hp.bounds,hp.correct _ (evaluate_realizes _ _ _ hp.good.topological)⟩⟩

end LeanEDA.LoweringProofs
