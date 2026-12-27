import LeanEDA.LoweringProofs
import LeanEDA.LoweringPrimitiveRules
import LeanEDA.WordDagSemantics

/-!
# A concrete, proof-backed entry point for normalized Word DAG lowering

The cold-cache theorem builds the reference semantics from the actual topological
word table. It instantiates the recursive theorem with proofs of the enabled
production primitives. The input environment only reads the pre-existing bound
buses; generated gates are never used to define their own reference outputs.
-/
namespace LeanEDA.LoweringProofs
open Backend Synth DagProofs BackendWordProofs LoweringCacheProofs

/-- A normalized compilation context, without any frontend resolution work. -/
def coldContext (words : Array WordIR.Word) (bindings : Std.HashMap String Bus)
    (builder : Builder) : Context :=
  {design := default, words := words, values := bindings, builder := builder}

/-- Interpret named inputs using only the graph that existed before lowering. -/
def bindingEnv (inputs states : Array Bool) (initial : Context) : InputEnv := fun width name =>
  match initial.values[name]? with
  | some bus => busWord width bus (contextValues inputs states initial)
  | none => 0

def BoundBindings (builder : Builder) (bindings : Std.HashMap String Bus) : Prop :=
  ∀ (name : String) (bus : Bus), bindings[name]? = some bus → Bounded builder.circuit.nodes.size bus.bits.toList

theorem coldStateInv (words : Array WordIR.Word) (bindings : Std.HashMap String Bus)
    (builder : Builder) (inputs states : Array Bool) (refs : RefEnv)
    (hg : Good builder) (hb : BoundBindings builder bindings) :
    StateInv words bindings inputs states
      (bindingEnv inputs states (coldContext words bindings builder)) refs
      (coldContext words bindings builder) := by
  refine ⟨rfl,rfl,CacheGood.empty _ _ _ _ _ hg rfl,?_⟩
  intro name bus hlookup
  refine ⟨rfl,hb name bus hlookup,?_⟩
  simp only [bindingEnv,coldContext,hlookup]

/-- Fully instantiated production lowering correctness for a cold normalized DAG.
The returned graph is compiled once; the conclusion holds for every input and
current-state bit array. The reference environment is constructed, not postulated.
Resource failures and unresolved/mistyped bindings are excluded by the actual
successful-run premise, rather than turned into arbitrary circuits. -/
theorem lowerWord_cold_refines
    (words : Array WordIR.Word) (bindings : Std.HashMap String Bus) (builder : Builder)
    (hg : Good builder) (hb : BoundBindings builder bindings)
    (htop : WordDagSemantics.Topological words)
    (hdefs : TableSupported verifiedFeatures bindings words)
    {width : Nat} (expr : WordIR.Expr width)
    (hs : Supported verifiedFeatures bindings expr)
    {after : Context} {out : Bus}
    (run : lowerWord expr (coldContext words bindings builder) = .ok (out,after)) :
    ∀ inputs states : Array Bool,
      let initial := coldContext words bindings builder
      let env := bindingEnv inputs states initial
      let refs := WordDagSemantics.wordRefs env words
      Lowered words bindings inputs states env refs initial after width out (expr.eval env refs) := by
  intro inputs states
  dsimp only
  let initial := coldContext words bindings builder
  let env := bindingEnv inputs states initial
  let refs := WordDagSemantics.wordRefs env words
  exact lowerWord_correct verifiedFeatures verifiedPrimitiveRules words bindings inputs states env refs
    hdefs (WordDagSemantics.wordRefs_consistent env words htop) expr
    (coldStateInv words bindings builder inputs states refs hg hb) hs run

/-- An output-only form of the same theorem uses the real Backend.evaluate. -/
theorem lowerWord_cold_evaluate
    (words : Array WordIR.Word) (bindings : Std.HashMap String Bus) (builder : Builder)
    (hg : Good builder) (hb : BoundBindings builder bindings)
    (htop : WordDagSemantics.Topological words)
    (hdefs : TableSupported verifiedFeatures bindings words)
    {width : Nat} (expr : WordIR.Expr width)
    (hs : Supported verifiedFeatures bindings expr)
    {after : Context} {out : Bus}
    (run : lowerWord expr (coldContext words bindings builder) = .ok (out,after))
    (inputs states : Array Bool) :
    let env := bindingEnv inputs states (coldContext words bindings builder)
    busWord width out (arrayValues (evaluate after.builder.circuit inputs states)) =
      expr.eval env (WordDagSemantics.wordRefs env words) :=
  (lowerWord_cold_refines words bindings builder hg hb htop hdefs expr hs run inputs states).denotes.correct


/-- Name presence only; this does not claim full IR well-formedness or matching
port widths. The actual successful lowering checks the referenced widths. -/
def InputsPresent (bindings : Std.HashMap String Bus) : WordIR.Expr width → Prop
  | .input _ name => ∃ bus, bindings[name]? = some bus
  | .ref .. | .const .. => True
  | .unary _ a | .resize _ a | .reduce _ a | .extract _ a => InputsPresent bindings a
  | .binary _ a b | .shift _ _ a b | .compare _ _ a b | .concat a b =>
    InputsPresent bindings a ∧ InputsPresent bindings b
  | .mux c a b => InputsPresent bindings c ∧ InputsPresent bindings a ∧ InputsPresent bindings b

def TableInputsPresent (bindings : Std.HashMap String Bus) (words : Array WordIR.Word) : Prop :=
  ∀ (id : Nat) (node : WordIR.Word), words[id]? = some node → InputsPresent bindings node.expr

/-- No constructor or primitive operation is excluded by the final verified rules. -/
theorem all_operators_supported_iff (bindings : Std.HashMap String Bus)
    {width : Nat} (expr : WordIR.Expr width) :
    Supported verifiedFeatures bindings expr ↔ InputsPresent bindings expr := by
  induction expr <;> simp_all [Supported,InputsPresent,verifiedFeatures]

theorem table_all_operators_supported_iff (bindings : Std.HashMap String Bus)
    (words : Array WordIR.Word) :
    TableSupported verifiedFeatures bindings words ↔ TableInputsPresent bindings words := by
  simp only [TableSupported,TableInputsPresent,all_operators_supported_iff]

/-- All current Word IR constructors and operations, with only named-input
presence as the syntactic scope condition. Primitive rules and reference
consistency are both constructed by the proof. -/
theorem lowerWord_all_ops_refines
    (words : Array WordIR.Word) (bindings : Std.HashMap String Bus) (builder : Builder)
    (hg : Good builder) (hb : BoundBindings builder bindings)
    (htop : WordDagSemantics.Topological words)
    (hinputs : TableInputsPresent bindings words)
    {width : Nat} (expr : WordIR.Expr width) (hs : InputsPresent bindings expr)
    {after : Context} {out : Bus}
    (run : lowerWord expr (coldContext words bindings builder) = .ok (out,after)) :
    ∀ inputs states : Array Bool,
      let initial := coldContext words bindings builder
      let env := bindingEnv inputs states initial
      let refs := WordDagSemantics.wordRefs env words
      Lowered words bindings inputs states env refs initial after width out (expr.eval env refs) :=
  lowerWord_cold_refines words bindings builder hg hb htop
    ((table_all_operators_supported_iff bindings words).mpr hinputs) expr
    ((all_operators_supported_iff bindings expr).mpr hs) run

end LeanEDA.LoweringProofs
