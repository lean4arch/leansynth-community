import LeanEDA.Backend
import Std.Data.HashMap.Lemmas

/-!
# Correctness of the executable shared NAND emitter

These theorems concern `Backend.fresh`, `Backend.nand`, `Backend.emitTree`
and `Backend.gate` themselves. `Good` states the graph and sharing-table
invariant required on entry. The cache is not trusted as an oracle: every
cached entry must point to the corresponding actual graph node.

The semantics assigns arbitrary values to primary-input/state leaves and
requires every constant/NAND node to satisfy its actual defining equation.
No statement here proves the RTL parser, Word IR normalizer or Verilog printer.
-/

namespace LeanEDA.DagProofs
open Backend

def NodeHolds (values : Wire → Bool) (i : Wire) : Node → Prop
  | .const b => values i = b
  | .nand a b => values i = !(values a && values b)
  | .input .. | .state .. => True

def Realizes (nodes : Array Node) (values : Wire → Bool) : Prop :=
  ∀ i n, nodes[i]? = some n → NodeHolds values i n

def Topological (nodes : Array Node) : Prop :=
  ∀ (i a b : Nat), nodes[i]? = some (Node.nand a b) → a < i ∧ b < i

structure Prefix (before after : Array Node) : Prop where
  size_le : before.size ≤ after.size
  lookup : ∀ i, i < before.size → after[i]? = before[i]?

theorem Prefix.refl (nodes : Array Node) : Prefix nodes nodes :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Prefix.trans {a b c : Array Node} (ab : Prefix a b) (bc : Prefix b c) :
    Prefix a c := by
  refine ⟨Nat.le_trans ab.size_le bc.size_le, ?_⟩
  intro i hi
  rw [bc.lookup i (Nat.lt_of_lt_of_le hi ab.size_le), ab.lookup i hi]

theorem Prefix.push (nodes : Array Node) (n : Node) : Prefix nodes (nodes.push n) := by
  refine ⟨by simp, ?_⟩
  intro i hi
  rw [Array.getElem?_push, if_neg (Nat.ne_of_lt hi)]

theorem lookup_bound {nodes : Array Node} {i : Nat} {n : Node}
    (h : nodes[i]? = some n) : i < nodes.size := by
  by_cases hi : i < nodes.size
  · exact hi
  · have hnone : nodes[i]? = none := Array.getElem?_eq_none (by omega)
    rw [hnone] at h
    contradiction

theorem Realizes.prefix {before after : Array Node} {values : Wire → Bool}
    (p : Prefix before after) (h : Realizes after values) : Realizes before values := by
  intro i n hi
  apply h i n
  rw [p.lookup i (lookup_bound hi), hi]

structure Good (builder : Builder) : Prop where
  zero : builder.circuit.nodes[0]? = some (.const false)
  one : builder.circuit.nodes[1]? = some (.const true)
  topological : Topological builder.circuit.nodes
  sharing : ∀ (key : Wire × Wire) (w : Wire), builder.sharing[key]? = some w →
    builder.circuit.nodes[w]? = some (Node.nand key.1 key.2)

theorem Good.size_ge_two {builder : Builder} (h : Good builder) :
    2 ≤ builder.circuit.nodes.size := by
  have := lookup_bound h.one
  omega

theorem good_empty : Good ({} : Builder) := by
  constructor
  · rfl
  · rfl
  · intro i a b hi
    have hb := lookup_bound hi
    have : i = 0 ∨ i = 1 := by simpa using (show i = 0 ∨ i = 1 from by
      have : i < 2 := hb
      omega)
    rcases this with rfl | rfl <;> simp at hi
  · intro key w h
    simp at h

/-- A total graph interpreter. The decreasing-index guard rejects cyclic edges;
    it disappears under `Topological`. Inputs and states are arbitrary leaves. -/
def value (nodes : Array Node) (leaves : Wire → Bool) (i : Wire) : Bool :=
  match nodes[i]? with
  | none => false
  | some (.const b) => b
  | some (.input ..) | some (.state ..) => leaves i
  | some (.nand a b) =>
    if _h : a < i ∧ b < i then !(value nodes leaves a && value nodes leaves b)
    else false
termination_by i
decreasing_by all_goals first | exact _h.1 | exact _h.2

theorem value_realizes (nodes : Array Node) (leaves : Wire → Bool)
    (ht : Topological nodes) : Realizes nodes (value nodes leaves) := by
  intro i n hn
  cases n with
  | const b => simp [NodeHolds, value, hn]
  | input name bit => trivial
  | state name bit => trivial
  | nand a b =>
    have hab := ht i a b hn
    change value nodes leaves i = !(value nodes leaves a && value nodes leaves b)
    rw [value]
    simp only [hn, dif_pos hab]

/-- Appending nodes cannot change the denotation of an existing wire. -/
theorem value_prefix {before after : Array Node} (p : Prefix before after)
    (ht : Topological before) (leaves : Wire → Bool) (i : Wire)
    (hi : i < before.size) : value after leaves i = value before leaves i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have hp := p.lookup i hi
    cases hn : before[i]? with
    | none => simp [value, hp, hn]
    | some n =>
      cases n with
      | const b => simp [value, hp, hn]
      | input name bit => simp [value, hp, hn]
      | state name bit => simp [value, hp, hn]
      | nand a b =>
        have hab := ht i a b hn
        have ha := ih a hab.1 (Nat.lt_trans hab.1 hi)
        have hb := ih b hab.2 (Nat.lt_trans hab.2 hi)
        conv => lhs; rw [value]
        conv => rhs; rw [value]
        simp only [hp, hn, dif_pos hab, ha, hb]

def NodeBelow (bound : Nat) : Node → Prop
  | .nand a b => a < bound ∧ b < bound
  | _ => True

def pushed (builder : Builder) (node : Node) : Builder :=
  {builder with circuit := {builder.circuit with nodes := builder.circuit.nodes.push node}}

theorem run_bind (f : Build α) (g : α → Build β) (s : Builder) :
    (f >>= g) s = match f s with
      | .error e => .error e
      | .ok (a, mid) => g a mid := by
  simp only [Bind.bind, StateT.bind]
  cases f s with
  | error e => rfl
  | ok p => cases p; rfl

theorem run_map (f : α → β) (g : Build α) (s : Builder) :
    (f <$> g) s = match g s with
      | .error e => .error e
      | .ok (a, mid) => .ok (f a, mid) := by
  simp only [Functor.map, StateT.map]
  cases g s with
  | error e => rfl
  | ok p => cases p; rfl

theorem run_pure (a : α) (s : Builder) : (pure a : Build α) s = .ok (a,s) := by rfl
theorem run_get (s : Builder) : (get : Build Builder) s = .ok (s,s) := by rfl
theorem run_set (s t : Builder) : (set t : Build PUnit) s = .ok (⟨⟩,t) := by rfl
theorem run_modify (f : Builder → Builder) (s : Builder) :
    (modify f : Build PUnit) s = .ok (⟨⟩,f s) := by rfl
theorem run_throw (e : String) (s : Builder) : (throw e : Build α) s = .error e := by rfl

theorem good_push {builder : Builder} (hg : Good builder) (node : Node)
    (hn : NodeBelow builder.circuit.nodes.size node) : Good (pushed builder node) := by
  have hsize := hg.size_ge_two
  constructor
  · simp only [pushed, Array.getElem?_push]
    rw [if_neg (by omega), hg.zero]
  · simp only [pushed, Array.getElem?_push]
    rw [if_neg (by omega), hg.one]
  · intro i a b hi
    simp only [pushed, Array.getElem?_push] at hi
    split at hi
    · next heq =>
      have he : node = Node.nand a b := Option.some.inj hi
      subst node
      simpa [NodeBelow, heq] using hn
    · exact hg.topological i a b hi
  · intro key w hw
    have hlookup := hg.sharing key w hw
    have hb := lookup_bound hlookup
    change (builder.circuit.nodes.push node)[w]? = _
    rw [Array.getElem?_push, if_neg (by omega), hlookup]

theorem fresh_run (builder : Builder) (node : Node) :
    fresh node builder =
      if builder.circuit.nodes.size >= 1000000 then
        .error "netlist node budget (1000000) exceeded"
      else .ok (builder.circuit.nodes.size, pushed builder node) := by
  by_cases h : builder.circuit.nodes.size >= 1000000 <;>
    simp [fresh, run_bind, run_get, run_set, run_map, run_throw, pushed, h]

theorem fresh_success {builder after : Builder} {node : Node} {w : Wire}
    (h : fresh node builder = .ok (w, after)) :
    w = builder.circuit.nodes.size ∧ after = pushed builder node := by
  rw [fresh_run] at h
  split at h
  · contradiction
  · cases h
    exact ⟨rfl, rfl⟩

theorem fresh_good {builder after : Builder} {node : Node} {w : Wire}
    (hg : Good builder) (hn : NodeBelow builder.circuit.nodes.size node)
    (run : fresh node builder = .ok (w, after)) :
    Good after ∧ Prefix builder.circuit.nodes after.circuit.nodes ∧
      w < after.circuit.nodes.size ∧ after.circuit.nodes[w]? = some node := by
  rcases fresh_success run with ⟨rfl, rfl⟩
  exact ⟨good_push hg node hn, Prefix.push _ _, by simp [pushed], Array.getElem?_push_size⟩

theorem nand_run (builder : Builder) (a b : Wire) :
    nand a b builder =
      match builder.sharing[(min a b, max a b)]? with
      | some w => .ok (w, builder)
      | none => match fresh (.nand (min a b) (max a b)) builder with
        | .error e => .error e
        | .ok (w, mid) => .ok (w, {mid with sharing := mid.sharing.insert (min a b, max a b) w}) := by
  cases hc : builder.sharing[(min a b, max a b)]? with
  | some w => simp [nand, run_bind, run_get, run_pure, hc]
  | none =>
    simp [nand, run_bind, run_get, run_map, run_modify, hc]
    cases fresh (.nand (min a b) (max a b)) builder with
    | error e => rfl
    | ok p => cases p; rfl

/-- A verified successful builder operation. The final valuation can be chosen
    after further graph construction, using `Realizes.prefix` to restrict it. -/
structure Emission (before after : Builder) (wire : Wire)
    (meaning : (Wire → Bool) → Bool) : Prop where
  good : Good after
  grows : Prefix before.circuit.nodes after.circuit.nodes
  bound : wire < after.circuit.nodes.size
  correct : ∀ values, Realizes after.circuit.nodes values → values wire = meaning values

theorem min_max_and (values : Wire → Bool) (a b : Wire) :
    (values (min a b) && values (max a b)) = (values a && values b) := by
  by_cases h : a ≤ b
  · rw [Nat.min_eq_left h, Nat.max_eq_right h]
  · have h' : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_ge h)
    rw [Nat.min_eq_right h', Nat.max_eq_left h', Bool.and_comm]

theorem nand_correct {builder after : Builder} {a b w : Wire}
    (hg : Good builder) (ha : a < builder.circuit.nodes.size)
    (hb : b < builder.circuit.nodes.size)
    (run : nand a b builder = .ok (w, after)) :
    Emission builder after w (fun values => !(values a && values b)) := by
  rw [nand_run] at run
  cases cache : builder.sharing[(min a b, max a b)]? with
  | some hit =>
    simp only [cache] at run
    cases run
    have hn := hg.sharing (min a b, max a b) w cache
    refine ⟨hg, Prefix.refl _, lookup_bound hn, ?_⟩
    intro values hv
    have he := hv w (.nand (min a b) (max a b)) hn
    simpa only [NodeHolds, min_max_and] using he
  | none =>
    simp only [cache] at run
    cases alloc : fresh (.nand (min a b) (max a b)) builder with
    | error e => simp [alloc] at run
    | ok result =>
      rcases result with ⟨next, mid⟩
      simp only [alloc] at run
      cases run
      rcases fresh_success alloc with ⟨rfl, rfl⟩
      have hm : min a b < builder.circuit.nodes.size ∧ max a b < builder.circuit.nodes.size :=
        ⟨Nat.lt_of_le_of_lt (Nat.min_le_left a b) ha, Nat.max_lt.mpr ⟨ha, hb⟩⟩
      have hpush := good_push hg (.nand (min a b) (max a b)) hm
      have hgood : Good {pushed builder (.nand (min a b) (max a b)) with
          sharing := (pushed builder (.nand (min a b) (max a b))).sharing.insert (min a b, max a b) builder.circuit.nodes.size} := by
        refine ⟨hpush.zero, hpush.one, hpush.topological, ?_⟩
        intro key cached hc
        simp only [Std.HashMap.getElem?_insert] at hc
        split at hc
        · next heq =>
          have heq' : (min a b, max a b) = key := eq_of_beq heq
          subst key
          have he := Option.some.inj hc
          subst cached
          exact Array.getElem?_push_size
        · exact hpush.sharing key cached hc
      refine ⟨hgood, Prefix.push _ _, by simp [pushed], ?_⟩
      intro values hv
      have hn : (builder.circuit.nodes.push (.nand (min a b) (max a b)))[builder.circuit.nodes.size]? =
          some (.nand (min a b) (max a b)) := Array.getElem?_push_size
      have he := hv builder.circuit.nodes.size (.nand (min a b) (max a b)) hn
      simpa only [NodeHolds, min_max_and] using he

def BoundNand (limit : Nat) : LeanEDA.Nand → Prop
  | .var i => i < limit
  | .zero | .one => True
  | .gate a b => BoundNand limit a ∧ BoundNand limit b

theorem BoundNand.mono {a b : Nat} (h : a ≤ b) (t : LeanEDA.Nand)
    (ht : BoundNand a t) : BoundNand b t := by
  induction t with
  | var i => exact Nat.lt_of_lt_of_le ht h
  | zero => trivial
  | one => trivial
  | gate x y hx hy => exact ⟨hx ht.1, hy ht.2⟩

theorem emitTree_gate_run (a b : LeanEDA.Nand) (builder : Builder) :
    emitTree (.gate a b) builder =
      match emitTree a builder with
      | .error e => .error e
      | .ok (x, s₁) => match emitTree b s₁ with
        | .error e => .error e
        | .ok (y, s₂) => nand x y s₂ := by
  simp only [emitTree, run_bind]
  cases emitTree a builder with
  | error e => rfl
  | ok p =>
    rcases p with ⟨x,s₁⟩
    dsimp only
    cases emitTree b s₁ with
    | error e => rfl
    | ok q => cases q; rfl

/-- The actual executable tree emitter, including cache hits and fresh nodes,
    preserves the Boolean value of every in-scope NAND tree. -/
theorem emitTree_correct (t : LeanEDA.Nand) {builder after : Builder} {w : Wire}
    (hg : Good builder) (ht : BoundNand builder.circuit.nodes.size t)
    (run : emitTree t builder = .ok (w, after)) :
    Emission builder after w (fun values => t.eval values) := by
  induction t generalizing builder after w with
  | var i =>
    simp only [emitTree, run_pure] at run
    cases run
    exact ⟨hg, Prefix.refl _, ht, fun _ _ => rfl⟩
  | zero =>
    simp only [emitTree, run_pure] at run
    cases run
    refine ⟨hg, Prefix.refl _, lookup_bound hg.zero, ?_⟩
    intro values hv
    exact hv 0 (.const false) hg.zero
  | one =>
    simp only [emitTree, run_pure] at run
    cases run
    refine ⟨hg, Prefix.refl _, lookup_bound hg.one, ?_⟩
    intro values hv
    exact hv 1 (.const true) hg.one
  | gate a b iha ihb =>
    rw [emitTree_gate_run] at run
    cases ra : emitTree a builder with
    | error e => simp [ra] at run
    | ok pa =>
      rcases pa with ⟨x,s₁⟩
      have ea := iha hg ht.1 ra
      simp only [ra] at run
      cases rb : emitTree b s₁ with
      | error e => simp [rb] at run
      | ok pb =>
        rcases pb with ⟨y,s₂⟩
        have eb := ihb ea.good (BoundNand.mono ea.grows.size_le b ht.2) rb
        simp only [rb] at run
        have en := nand_correct eb.good (Nat.lt_of_lt_of_le ea.bound eb.grows.size_le) eb.bound run
        refine ⟨en.good, (ea.grows.trans eb.grows).trans en.grows, en.bound, ?_⟩
        intro values hv
        have va := ea.correct values (Realizes.prefix (eb.grows.trans en.grows) hv)
        have vb := eb.correct values (Realizes.prefix en.grows hv)
        have vn := en.correct values hv
        simpa only [LeanEDA.Nand.eval, va, vb] using vn

def BoundExpr (limit : Nat) : LeanEDA.Expr → Prop
  | .var i => i < limit
  | .zero | .one => True
  | .neg a => BoundExpr limit a
  | .conj a b | .disj a b | .xor a b => BoundExpr limit a ∧ BoundExpr limit b
  | .mux c a b => BoundExpr limit c ∧ BoundExpr limit a ∧ BoundExpr limit b

theorem bound_mkNot {limit : Nat} {a : LeanEDA.Expr} (h : BoundExpr limit a) :
    BoundExpr limit (LeanEDA.mkNot a) := by
  cases a <;> simp_all [LeanEDA.mkNot, BoundExpr]

theorem bound_foldAnd {limit : Nat} {a b : LeanEDA.Expr}
    (ha : BoundExpr limit a) (hb : BoundExpr limit b) :
    BoundExpr limit (LeanEDA.foldAnd a b) := by
  unfold LeanEDA.foldAnd
  split <;> simp_all [BoundExpr]

theorem bound_foldOr {limit : Nat} {a b : LeanEDA.Expr}
    (ha : BoundExpr limit a) (hb : BoundExpr limit b) :
    BoundExpr limit (LeanEDA.foldOr a b) := by
  unfold LeanEDA.foldOr
  split <;> simp_all [BoundExpr]

theorem bound_foldXor {limit : Nat} {a b : LeanEDA.Expr}
    (ha : BoundExpr limit a) (hb : BoundExpr limit b) :
    BoundExpr limit (LeanEDA.foldXor a b) := by
  unfold LeanEDA.foldXor
  split <;> simp_all [BoundExpr, bound_mkNot]

theorem bound_foldMux {limit : Nat} {c a b : LeanEDA.Expr}
    (hc : BoundExpr limit c) (ha : BoundExpr limit a) (hb : BoundExpr limit b) :
    BoundExpr limit (LeanEDA.foldMux c a b) := by
  unfold LeanEDA.foldMux
  split <;> simp_all [BoundExpr, bound_mkNot]

theorem bound_mkAnd {limit : Nat} {a b : LeanEDA.Expr}
    (ha : BoundExpr limit a) (hb : BoundExpr limit b) :
    BoundExpr limit (LeanEDA.mkAnd a b) := by
  unfold LeanEDA.mkAnd
  split
  · exact ha
  · split
    · trivial
    · split
      · trivial
      · exact bound_foldAnd ha hb

theorem bound_mkOr {limit : Nat} {a b : LeanEDA.Expr}
    (ha : BoundExpr limit a) (hb : BoundExpr limit b) :
    BoundExpr limit (LeanEDA.mkOr a b) := by
  unfold LeanEDA.mkOr
  split
  · exact ha
  · split
    · trivial
    · split
      · trivial
      · exact bound_foldOr ha hb

theorem bound_mkXor {limit : Nat} {a b : LeanEDA.Expr}
    (ha : BoundExpr limit a) (hb : BoundExpr limit b) :
    BoundExpr limit (LeanEDA.mkXor a b) := by
  unfold LeanEDA.mkXor
  split
  · trivial
  · split
    · trivial
    · split
      · trivial
      · exact bound_foldXor ha hb

theorem bound_mkMux {limit : Nat} {c a b : LeanEDA.Expr}
    (hc : BoundExpr limit c) (ha : BoundExpr limit a) (hb : BoundExpr limit b) :
    BoundExpr limit (LeanEDA.mkMux c a b) := by
  unfold LeanEDA.mkMux
  split
  · exact ha
  · exact bound_foldMux hc ha hb

theorem simplify_bound (limit : Nat) (e : LeanEDA.Expr) (h : BoundExpr limit e) :
    BoundExpr limit (LeanEDA.simplify e) := by
  induction e with
  | var i => exact h
  | zero => trivial
  | one => trivial
  | neg a ih => exact bound_mkNot (ih h)
  | conj a b ia ib => exact bound_mkAnd (ia h.1) (ib h.2)
  | disj a b ia ib => exact bound_mkOr (ia h.1) (ib h.2)
  | xor a b ia ib => exact bound_mkXor (ia h.1) (ib h.2)
  | mux c a b ic ia ib => exact bound_mkMux (ic h.1) (ia h.2.1) (ib h.2.2)

theorem lower_bound (limit : Nat) (e : LeanEDA.Expr) (h : BoundExpr limit e) :
    BoundNand limit (LeanEDA.lower e) := by
  induction e <;> simp_all [LeanEDA.lower, LeanEDA.nNot, LeanEDA.nAnd, LeanEDA.nOr,
    LeanEDA.nXor, LeanEDA.nMux, BoundExpr, BoundNand]

theorem compile_bound (limit : Nat) (e : LeanEDA.Expr) (h : BoundExpr limit e) :
    BoundNand limit (LeanEDA.compile e) :=
  lower_bound limit _ (simplify_bound limit e h)

/-- Generic correctness for the Boolean-template operation that production
    arithmetic circuits call. This composes proved simplification/NAND lowering
    with proved actual graph allocation and sharing. -/
theorem gate_correct (e : LeanEDA.Expr) {builder after : Builder} {w : Wire}
    (hg : Good builder) (he : BoundExpr builder.circuit.nodes.size e)
    (run : gate e builder = .ok (w, after)) :
    Emission builder after w (fun values => e.eval values) := by
  have h := emitTree_correct (LeanEDA.compile e) hg (compile_bound _ e he) run
  refine ⟨h.good, h.grows, h.bound, ?_⟩
  intro values hv
  rw [h.correct values hv, LeanEDA.compile_correct]

theorem bound_atom {limit a : Nat} (h : a < limit) : BoundExpr limit (atom a) := by
  unfold atom
  split
  · trivial
  · split
    · trivial
    · exact h

theorem atom_eval {builder : Builder} {values : Wire → Bool} (hg : Good builder)
    (hv : Realizes builder.circuit.nodes values) (a : Wire) :
    (atom a).eval values = values a := by
  have hzero : values 0 = false := hv 0 (.const false) hg.zero
  have hone : values 1 = true := hv 1 (.const true) hg.one
  by_cases h0 : a = 0
  · subst a
    simp [atom, LeanEDA.Expr.eval, hzero]
  · by_cases h1 : a = 1
    · subst a
      simp [atom, LeanEDA.Expr.eval, hone]
    · simp [atom, h0, h1, LeanEDA.Expr.eval]

theorem inv_correct {builder after : Builder} {a w : Wire}
    (hg : Good builder) (ha : a < builder.circuit.nodes.size)
    (run : inv a builder = .ok (w, after)) :
    Emission builder after w (fun values => !(values a)) := by
  have h := gate_correct (.neg (atom a)) hg (bound_atom ha) run
  refine ⟨h.good, h.grows, h.bound, ?_⟩
  intro values hv
  rw [h.correct values hv]
  simp only [LeanEDA.Expr.eval, atom_eval h.good hv]

theorem and2_correct {builder after : Builder} {a b w : Wire}
    (hg : Good builder) (ha : a < builder.circuit.nodes.size)
    (hb : b < builder.circuit.nodes.size)
    (run : and2 a b builder = .ok (w, after)) :
    Emission builder after w (fun values => values a && values b) := by
  have h := gate_correct (.conj (atom a) (atom b)) hg ⟨bound_atom ha,bound_atom hb⟩ run
  refine ⟨h.good, h.grows, h.bound, ?_⟩
  intro values hv
  rw [h.correct values hv]
  simp only [LeanEDA.Expr.eval, atom_eval h.good hv]

theorem or2_correct {builder after : Builder} {a b w : Wire}
    (hg : Good builder) (ha : a < builder.circuit.nodes.size)
    (hb : b < builder.circuit.nodes.size)
    (run : or2 a b builder = .ok (w, after)) :
    Emission builder after w (fun values => values a || values b) := by
  have h := gate_correct (.disj (atom a) (atom b)) hg ⟨bound_atom ha,bound_atom hb⟩ run
  refine ⟨h.good, h.grows, h.bound, ?_⟩
  intro values hv
  rw [h.correct values hv]
  simp only [LeanEDA.Expr.eval, atom_eval h.good hv]

theorem xor2_correct {builder after : Builder} {a b w : Wire}
    (hg : Good builder) (ha : a < builder.circuit.nodes.size)
    (hb : b < builder.circuit.nodes.size)
    (run : xor2 a b builder = .ok (w, after)) :
    Emission builder after w (fun values => values a ^^ values b) := by
  have h := gate_correct (.xor (atom a) (atom b)) hg ⟨bound_atom ha,bound_atom hb⟩ run
  refine ⟨h.good, h.grows, h.bound, ?_⟩
  intro values hv
  rw [h.correct values hv]
  simp only [LeanEDA.Expr.eval, atom_eval h.good hv]

theorem mux_correct {builder after : Builder} {s a b w : Wire}
    (hg : Good builder) (hs : s < builder.circuit.nodes.size)
    (ha : a < builder.circuit.nodes.size) (hb : b < builder.circuit.nodes.size)
    (run : mux s a b builder = .ok (w, after)) :
    Emission builder after w (fun values => if values s then values a else values b) := by
  have h := gate_correct (.mux (atom s) (atom a) (atom b)) hg
    ⟨bound_atom hs,bound_atom ha,bound_atom hb⟩ run
  refine ⟨h.good, h.grows, h.bound, ?_⟩
  intro values hv
  rw [h.correct values hv]
  simp only [LeanEDA.Expr.eval, atom_eval h.good hv]

/-- The emitter theorem specialized to an actual, total graph denotation. -/
theorem gate_value_correct (e : LeanEDA.Expr) {builder after : Builder} {w : Wire}
    (hg : Good builder) (he : BoundExpr builder.circuit.nodes.size e)
    (run : gate e builder = .ok (w, after)) (leaves : Wire → Bool) :
    value after.circuit.nodes leaves w = e.eval (value after.circuit.nodes leaves) := by
  have h := gate_correct e hg he run
  exact h.correct _ (value_realizes _ _ h.good.topological)

theorem expr_eval_eq_of_scoped_agreement (e : LeanEDA.Expr) (limit : Nat)
    (he : BoundExpr limit e) (v₁ v₂ : Wire → Bool)
    (agree : ∀ i, i < limit → v₁ i = v₂ i) : e.eval v₁ = e.eval v₂ := by
  induction e with
  | var i => exact agree i he
  | zero => rfl
  | one => rfl
  | neg a ih => simp only [LeanEDA.Expr.eval, ih he]
  | conj a b ia ib => simp only [LeanEDA.Expr.eval, ia he.1, ib he.2]
  | disj a b ia ib => simp only [LeanEDA.Expr.eval, ia he.1, ib he.2]
  | xor a b ia ib => simp only [LeanEDA.Expr.eval, ia he.1, ib he.2]
  | mux c a b ic ia ib => simp only [LeanEDA.Expr.eval, ic he.1, ia he.2.1, ib he.2.2]

/-- The emitted wire denotes the source Boolean expression in the original
    graph environment; newly allocated wires do not change any source value. -/
theorem gate_value_from_original (e : LeanEDA.Expr) {builder after : Builder} {w : Wire}
    (hg : Good builder) (he : BoundExpr builder.circuit.nodes.size e)
    (run : gate e builder = .ok (w, after)) (leaves : Wire → Bool) :
    value after.circuit.nodes leaves w = e.eval (value builder.circuit.nodes leaves) := by
  have h := gate_correct e hg he run
  rw [gate_value_correct e hg he run leaves]
  apply expr_eval_eq_of_scoped_agreement e _ he
  intro i hi
  exact value_prefix h.grows hg.topological leaves i hi

end LeanEDA.DagProofs
