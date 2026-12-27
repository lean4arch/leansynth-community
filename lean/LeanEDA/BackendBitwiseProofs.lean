import LeanEDA.BusStructuralProofs
import Init.Data.Array.Monadic
import Init.Data.List.Monadic

/-!
# Bitwise operations in the actual array-based backend

The monadic traversals here are the standard executable List/Array operations.
Their stateful proof composes the real primitive emitters and preserves the
shared-graph invariant, rather than replacing production traversal by a model.
-/
namespace LeanEDA.BackendBitwiseProofs
open Backend DagProofs BackendWordProofs BackendBusProofs BusStructuralProofs

/-- Every source wire needed by an item is in the current graph. -/
def ItemsBounded (limit : Nat) (needs : α → List Wire) (items : List α) : Prop :=
  ∀ item ∈ items, Bounded limit (needs item)

theorem ItemsBounded.mono {before after : Nat} (hle : before ≤ after)
    {needs : α → List Wire} {items : List α} (h : ItemsBounded before needs items) :
    ItemsBounded after needs items := by
  intro item hi
  exact (h item hi).mono hle

theorem ItemsBounded.tail {limit : Nat} {needs : α → List Wire} {item : α} {items : List α}
    (h : ItemsBounded limit needs (item::items)) : ItemsBounded limit needs items := by
  intro x hx
  exact h x (List.mem_cons_of_mem item hx)

structure MappedEmission (items : List α) (before after : Builder) (out : List Wire)
    (meaning : (Wire → Bool) → α → Bool) : Prop where
  good : Good after
  grows : Prefix before.circuit.nodes after.circuit.nodes
  bounds : Bounded after.circuit.nodes.size out
  length_eq : out.length = items.length
  correct : ∀ values, Realizes after.circuit.nodes values →
    out.map values = items.map (meaning values)

theorem list_mapM_cons_run (f : α → Build Wire) (item : α) (items : List α) (before : Builder) :
    (item::items).mapM f before =
      match f item before with
      | .error e => Except.error e
      | .ok (head,mid) =>
        match items.mapM f mid with
        | .error e => Except.error e
        | .ok (tail,after) => Except.ok (head::tail,after) := by
  simp only [List.mapM_cons,Bind.bind,StateT.bind,Functor.map,StateT.map,Pure.pure,StateT.pure]
  cases f item before with
  | error e => rfl
  | ok p =>
    rcases p with ⟨head,mid⟩
    simp only [Except.bind,Except.pure]
    cases items.mapM f mid with
    | error e => rfl
    | ok p => cases p; rfl

/-- Generic successful `List.mapM` execution with real graph-emitting cells. -/
theorem list_mapM_correct (f : α → Build Wire) (needs : α → List Wire)
    (meaning : (Wire → Bool) → α → Bool)
    (cell : ∀ (item : α) {before after : Builder} {out : Wire}, Good before →
      Bounded before.circuit.nodes.size (needs item) →
      f item before = .ok (out,after) → Emission before after out (fun v => meaning v item))
    (items : List α) {before after : Builder} {out : List Wire}
    (hg : Good before) (hb : ItemsBounded before.circuit.nodes.size needs items)
    (run : items.mapM f before = .ok (out,after)) :
    MappedEmission items before after out meaning := by
  induction items generalizing before after out with
  | nil =>
    simp only [List.mapM_nil,run_pure] at run
    cases run
    exact ⟨hg,Prefix.refl _,by intro w hw; simp at hw,rfl,fun _ _ => rfl⟩
  | cons item items ih =>
    rw [list_mapM_cons_run] at run
    cases hc : f item before with
    | error e => simp [hc] at run
    | ok p =>
      rcases p with ⟨head,mid⟩
      simp only [hc] at run
      have hcell := cell item hg (hb item List.mem_cons_self) hc
      cases hr : items.mapM f mid with
      | error e => simp [hr] at run
      | ok p =>
        rcases p with ⟨tail,finish⟩
        simp only [hr] at run
        cases run
        have ht := ih hcell.good (hb.tail.mono hcell.grows.size_le) hr
        refine ⟨ht.good,hcell.grows.trans ht.grows,?_,?_,?_⟩
        · intro w hw
          rcases List.mem_cons.mp hw with rfl | hw
          · exact Nat.lt_of_lt_of_le hcell.bound ht.grows.size_le
          · exact ht.bounds w hw
        · simpa using congrArg Nat.succ ht.length_eq
        · intro values hv
          have hh := hcell.correct values (Realizes.prefix ht.grows hv)
          have ht' := ht.correct values hv
          simpa only [List.map_cons,hh] using congrArg (meaning values item :: ·) ht'

/-- The real Array.mapM implementation is related to the same list traversal
    by the standard library's proved theorem. -/
theorem array_mapM_correct (f : α → Build Wire) (needs : α → List Wire)
    (meaning : (Wire → Bool) → α → Bool)
    (cell : ∀ (item : α) {before after : Builder} {out : Wire}, Good before →
      Bounded before.circuit.nodes.size (needs item) →
      f item before = .ok (out,after) → Emission before after out (fun v => meaning v item))
    (items : Array α) {before after : Builder} {out : Array Wire}
    (hg : Good before) (hb : ItemsBounded before.circuit.nodes.size needs items.toList)
    (run : items.mapM f before = .ok (out,after)) :
    MappedEmission items.toList before after out.toList meaning := by
  rw [Array.mapM_eq_mapM_toList,run_map] at run
  cases hr : items.toList.mapM f before with
  | error e => rw [hr] at run; contradiction
  | ok p =>
    rcases p with ⟨result,finish⟩
    simp only [hr] at run
    cases run
    simpa only [List.toList_toArray] using list_mapM_correct f needs meaning cell items.toList hg hb hr

/-- A valid indexed wire denotes the corresponding actual bus bit. -/
theorem busWord_bit (width : Nat) (bus : Bus) (values : Wire → Bool)
    (hw : bus.width = width) (i : Nat) (hi : i < width) :
    (busWord width bus values).getLsbD i = values bus.bits[i]! := by
  have hb : i < bus.bits.size := by simpa [Bus.bits,hw] using hi
  rw [busWord_getLsbD]
  simp only [hi,decide_true,Bool.true_and,List.getD_eq_getElem?_getD,List.getElem?_map,
    Array.getElem?_toList,Array.getElem?_eq_getElem hb,getElem!_pos bus.bits i hb]
  rfl

theorem bounded_getElem! (bus : Bus) {limit i : Nat}
    (hb : Bounded limit bus.bits.toList) (hi : i < bus.width) : bus.bits[i]! < limit := by
  have hi' : i < bus.bits.size := by simpa [Bus.bits] using hi
  rw [getElem!_pos bus.bits i hi']
  exact hb _ (by simpa only [Array.mem_toList_iff] using
    Array.mem_of_getElem? (Array.getElem?_eq_getElem hi'))

theorem unary_run (f : Wire → Build Wire) (a : Bus) (before : Builder) :
    unary f a before =
      match a.bits.mapM f before with
      | .error e => Except.error e
      | .ok (out,after) => Except.ok (Bus.ofArray out,after) := by
  simp only [unary,run_bind,run_map,run_pure]
  cases a.bits.mapM f before with
  | error e => rfl
  | ok p => cases p; rfl

/-- The real array-mapped inverter, expressed first as bit-list equality. -/
theorem unary_inv_mapped (a : Bus) {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (run : unary inv a before = .ok (out,after)) :
    MappedEmission a.bits.toList before after out.bits.toList (fun values wire => !(values wire)) := by
  rw [unary_run] at run
  cases hr : a.bits.mapM inv before with
  | error e => simp [hr] at run
  | ok p =>
    rcases p with ⟨outBits,finish⟩
    simp only [hr] at run
    cases run
    apply array_mapM_correct inv (fun wire => [wire]) _ ?_ a.bits hg ?_ hr
    · intro wire before after out hg hb hr
      exact inv_correct hg (hb wire (by simp)) hr
    · intro wire hw x hx
      simp only [List.mem_singleton] at hx
      subst x
      exact ha wire hw

/-- Actual bitwise inversion has modular BitVec complement semantics. -/
theorem unary_inv_correct (a : Bus) {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (run : unary inv a before = .ok (out,after)) :
    BusEmission before after out a.width (fun values => ~~~(busWord a.width a values)) := by
  have h := unary_inv_mapped a hg ha run
  refine ⟨h.good,h.grows,h.bounds,?_,?_⟩
  · simpa only [bits_length] using h.length_eq
  · intro values hv
    have he := h.correct values hv
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_not,busWord_getLsbD]
    simp only [hi,decide_true,Bool.true_and,he]
    rw [busWord_bit a.width a values rfl i hi]
    have hib : i < a.bits.size := by simpa [Bus.bits] using hi
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,Array.getElem?_toList,
      Array.getElem?_eq_getElem hib,getElem!_pos a.bits i hib]
    rfl

theorem binary_run (f : Wire → Wire → Build Wire) (a b : Bus) (before : Builder) :
    binary f a b before =
      match (Array.range (max a.width b.width)).mapM (fun i =>
          f (resize a (max a.width b.width)).bits[i]!
            (resize b (max a.width b.width)).bits[i]!) before with
      | .error e => Except.error e
      | .ok (out,after) => Except.ok (Bus.ofArray out,after) := by
  simp only [binary,run_bind,run_map,run_pure]
  cases (Array.range (max a.width b.width)).mapM (fun i =>
      f (resize a (max a.width b.width)).bits[i]!
        (resize b (max a.width b.width)).bits[i]!) before with
  | error e => rfl
  | ok p => cases p; rfl

theorem binary_mapped (f : Wire → Wire → Build Wire) (op : Bool → Bool → Bool)
    (cell : ∀ {before after : Builder} {a b out : Wire}, Good before →
      a < before.circuit.nodes.size → b < before.circuit.nodes.size →
      f a b before = .ok (out,after) → Emission before after out (fun v => op (v a) (v b)))
    (a b : Bus) {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : binary f a b before = .ok (out,after)) :
    MappedEmission (Array.range (max a.width b.width)).toList before after out.bits.toList
      (fun values i => op (values (resize a (max a.width b.width)).bits[i]!)
        (values (resize b (max a.width b.width)).bits[i]!)) := by
  have hz : 0 < before.circuit.nodes.size :=
    Nat.lt_of_lt_of_le (by decide : 0 < 2) hg.size_ge_two
  have hab := resize_bounded a (max a.width b.width) ha hz
  have hbb := resize_bounded b (max a.width b.width) hb hz
  rw [binary_run] at run
  cases hr : (Array.range (max a.width b.width)).mapM (fun i =>
      f (resize a (max a.width b.width)).bits[i]!
        (resize b (max a.width b.width)).bits[i]!) before with
  | error e => simp [hr] at run
  | ok p =>
    rcases p with ⟨outBits,finish⟩
    simp only [hr] at run
    cases run
    apply array_mapM_correct _ (fun i =>
      [(resize a (max a.width b.width)).bits[i]!,
       (resize b (max a.width b.width)).bits[i]!]) _ ?_ _ hg ?_ hr
    · intro i before after out hg hi run
      exact cell hg hi.head hi.tail.head run
    · intro i hi
      have hiw : i < max a.width b.width := by simpa using hi
      have hai := bounded_getElem! (resize a (max a.width b.width)) hab (by simpa using hiw)
      have hbi := bounded_getElem! (resize b (max a.width b.width)) hbb (by simpa using hiw)
      intro wire hw
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
      rcases hw with rfl | rfl
      · exact hai
      · exact hbi

/-- A pointwise Boolean cell specification lifts to the actual public binary
    operation, including zero extension and the Array.range traversal. -/
theorem binary_correct (f : Wire → Wire → Build Wire) (op : Bool → Bool → Bool)
    (wordOp : (width : Nat) → BitVec width → BitVec width → BitVec width)
    (wordBits : ∀ (width : Nat) (a b : BitVec width) (i : Nat),
      (wordOp width a b).getLsbD i = op (a.getLsbD i) (b.getLsbD i))
    (cell : ∀ {before after : Builder} {a b out : Wire}, Good before →
      a < before.circuit.nodes.size → b < before.circuit.nodes.size →
      f a b before = .ok (out,after) → Emission before after out (fun v => op (v a) (v b)))
    (a b : Bus) {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : binary f a b before = .ok (out,after)) :
    BusEmission before after out (max a.width b.width) (fun values =>
      wordOp (max a.width b.width) (busWord (max a.width b.width) a values)
        (busWord (max a.width b.width) b values)) := by
  have h := binary_mapped f op cell a b hg ha hb run
  refine ⟨h.good,h.grows,h.bounds,?_,?_⟩
  · simpa only [bits_length,Array.length_toList,Array.size_range] using h.length_eq
  · intro values hv
    have hz : values 0 = false := hv 0 (.const false) h.good.zero
    have he := h.correct values hv
    rw [← busWord_resize (max a.width b.width) a values hz,
      ← busWord_resize (max a.width b.width) b values hz]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [wordBits,busWord_bit _ _ values (resize_width a _) i hi,
      busWord_bit _ _ values (resize_width b _) i hi,busWord_getLsbD]
    simp only [hi,decide_true,Bool.true_and,he,List.getD_eq_getElem?_getD,
      List.getElem?_map,Array.getElem?_toList,Array.getElem?_range,if_pos hi,if_true]
    rfl

theorem binary_and_correct (a b : Bus) {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : binary and2 a b before = .ok (out,after)) :
    BusEmission before after out (max a.width b.width) (fun values =>
      busWord (max a.width b.width) a values &&& busWord (max a.width b.width) b values) :=
  binary_correct and2 Bool.and (fun _ a b => a &&& b)
    (fun _ _ _ _ => BitVec.getLsbD_and) (fun hg ha hb run => and2_correct hg ha hb run)
    a b hg ha hb run

theorem binary_or_correct (a b : Bus) {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : binary or2 a b before = .ok (out,after)) :
    BusEmission before after out (max a.width b.width) (fun values =>
      busWord (max a.width b.width) a values ||| busWord (max a.width b.width) b values) :=
  binary_correct or2 Bool.or (fun _ a b => a ||| b)
    (fun _ _ _ _ => BitVec.getLsbD_or) (fun hg ha hb run => or2_correct hg ha hb run)
    a b hg ha hb run

theorem binary_xor_correct (a b : Bus) {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : binary xor2 a b before = .ok (out,after)) :
    BusEmission before after out (max a.width b.width) (fun values =>
      busWord (max a.width b.width) a values ^^^ busWord (max a.width b.width) b values) :=
  binary_correct xor2 Bool.xor (fun _ a b => a ^^^ b)
    (fun _ _ _ _ => BitVec.getLsbD_xor) (fun hg ha hb run => xor2_correct hg ha hb run)
    a b hg ha hb run

/-- Explicit-width forms avoid dependent casts when composing lowered children. -/
theorem unary_inv_correct_at (width : Nat) (a : Bus) (hw : width = a.width)
    {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (run : unary inv a before = .ok (out,after)) :
    BusEmission before after out width (fun values => ~~~(busWord width a values)) := by
  subst width
  exact unary_inv_correct a hg ha run

theorem add_correct_at (width : Nat) (a b : Bus) (cin : Wire)
    (hw : width = max a.width b.width) {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList) (hc : cin < before.circuit.nodes.size)
    (run : add a b cin before = .ok (out,after)) :
    BusEmission before after out width (fun values =>
      busWord width a values + busWord width b values + BitVec.ofNat width (boolNat (values cin))) := by
  subst width
  exact add_bus_correct a b cin hg ha hb hc run

theorem sub_run (a b : Bus) (before : Builder) :
    sub a b before =
      match unary inv (resize b (max a.width b.width)) before with
      | .error e => Except.error e
      | .ok (complement,mid) => add (resize a (max a.width b.width)) complement 1 mid := by
  simp only [sub,run_bind]
  cases unary inv (resize b (max a.width b.width)) before with
  | error e => rfl
  | ok p => cases p; rfl

/-- The production subtractor is exactly resized complement plus carry-in one.
    The composed theorem includes the actual intermediate array and graph. -/
theorem sub_correct (a b : Bus) {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : sub a b before = .ok (out,after)) :
    BusEmission before after out (max a.width b.width) (fun values =>
      busWord (max a.width b.width) a values - busWord (max a.width b.width) b values) := by
  have hz : 0 < before.circuit.nodes.size :=
    Nat.lt_of_lt_of_le (by decide : 0 < 2) hg.size_ge_two
  have hab := resize_bounded a (max a.width b.width) ha hz
  have hbb := resize_bounded b (max a.width b.width) hb hz
  rw [sub_run] at run
  cases hr : unary inv (resize b (max a.width b.width)) before with
  | error e => simp [hr] at run
  | ok p =>
    rcases p with ⟨complement,mid⟩
    simp only [hr] at run
    have hn := unary_inv_correct_at (max a.width b.width) _ (by simp) hg hbb hr
    have hwidth : max a.width b.width = max (resize a (max a.width b.width)).width complement.width := by
      simp only [resize_width,hn.width_eq,Nat.max_self]
    have hadd := add_correct_at (max a.width b.width) (resize a (max a.width b.width)) complement 1
      hwidth hn.good (hab.mono hn.grows.size_le) hn.bounds
      (Nat.lt_of_lt_of_le (by decide : 1 < 2) hn.good.size_ge_two) run
    refine ⟨hadd.good,hn.grows.trans hadd.grows,hadd.bounds,hadd.width_eq,?_⟩
    intro values hv
    have hnval := hn.correct values (Realizes.prefix hadd.grows hv)
    have hzero : values 0 = false := hv 0 (.const false) hadd.good.zero
    have hone : values 1 = true := hv 1 (.const true) hadd.good.one
    rw [hadd.correct values hv,hnval,busWord_resize _ a values hzero,
      busWord_resize _ b values hzero,hone]
    simp only [boolNat,if_true]
    rw [BitVec.add_assoc,← BitVec.neg_eq_not_add,BitVec.add_neg_eq_sub]

theorem foldlM_cons_run (f : Wire → Wire → Build Wire) (head acc : Wire)
    (tail : List Wire) (before : Builder) :
    (head::tail).foldlM f acc before =
      match f acc head before with
      | .error e => Except.error e
      | .ok (next,mid) => tail.foldlM f next mid := by
  simp only [List.foldlM_cons,run_bind]
  cases f acc head before with
  | error e => rfl
  | ok p => cases p; rfl

/-- Generic reduction loop with arbitrary initial carry/accumulator wire. -/
theorem list_foldlM_correct (f : Wire → Wire → Build Wire) (op : Bool → Bool → Bool)
    (cell : ∀ {before after : Builder} {a b out : Wire}, Good before →
      a < before.circuit.nodes.size → b < before.circuit.nodes.size →
      f a b before = .ok (out,after) → Emission before after out (fun v => op (v a) (v b)))
    (wires : List Wire) (acc : Wire) {before after : Builder} {out : Wire}
    (hg : Good before) (hw : Bounded before.circuit.nodes.size wires)
    (ha : acc < before.circuit.nodes.size)
    (run : (wires.foldlM f acc) before = .ok (out,after)) :
    Emission before after out (fun values => (wires.map values).foldl op (values acc)) := by
  induction wires generalizing acc before after out with
  | nil =>
    simp only [List.foldlM_nil,run_pure] at run
    cases run
    exact ⟨hg,Prefix.refl _,ha,fun _ _ => rfl⟩
  | cons head tail ih =>
    rw [foldlM_cons_run] at run
    cases hr : f acc head before with
    | error e => simp [hr] at run
    | ok p =>
      rcases p with ⟨next,mid⟩
      simp only [hr] at run
      have hc := cell hg ha hw.head hr
      have ht := ih next hc.good (hw.tail.mono hc.grows.size_le) hc.bound run
      refine ⟨ht.good,hc.grows.trans ht.grows,ht.bound,?_⟩
      intro values hv
      have hs := hc.correct values (Realizes.prefix ht.grows hv)
      simpa only [List.map_cons,List.foldl_cons,hs] using ht.correct values hv

theorem array_foldlM_correct (f : Wire → Wire → Build Wire) (op : Bool → Bool → Bool)
    (cell : ∀ {before after : Builder} {a b out : Wire}, Good before →
      a < before.circuit.nodes.size → b < before.circuit.nodes.size →
      f a b before = .ok (out,after) → Emission before after out (fun v => op (v a) (v b)))
    (wires : Array Wire) (acc : Wire) {before after : Builder} {out : Wire}
    (hg : Good before) (hw : Bounded before.circuit.nodes.size wires.toList)
    (ha : acc < before.circuit.nodes.size)
    (run : (wires.foldlM f acc) before = .ok (out,after)) :
    Emission before after out (fun values => (wires.toList.map values).foldl op (values acc)) := by
  rw [← Array.foldlM_toList] at run
  exact list_foldlM_correct f op cell wires.toList acc hg hw ha run

theorem foldl_or_any (bits : List Bool) (initial : Bool) :
    bits.foldl Bool.or initial = (initial || bits.any id) := by
  induction bits generalizing initial with
  | nil => simp
  | cons bit bits ih =>
    simp only [List.foldl_cons,List.any_cons,ih,id_eq]
    cases initial <;> cases bit <;> rfl

theorem foldl_and_all (bits : List Bool) (initial : Bool) :
    bits.foldl Bool.and initial = (initial && bits.all id) := by
  induction bits generalizing initial with
  | nil => simp
  | cons bit bits ih =>
    simp only [List.foldl_cons,List.all_cons,ih,id_eq]
    cases initial <;> cases bit <;> rfl

theorem any_bitsValue (bits : List Bool) : bits.any id = decide (bitsValue bits ≠ 0) := by
  induction bits with
  | nil => simp [bitsValue]
  | cons bit bits ih =>
    cases bit <;> simp [bitsValue,boolNat,List.any_cons,ih]

/-- Production anyBit is true precisely for a nonzero bus value. -/
theorem anyBit_correct (a : Bus) {before after : Builder} {out : Wire}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (run : anyBit a before = .ok (out,after)) :
    Emission before after out (fun values => decide ((busWord a.width a values).toNat ≠ 0)) := by
  have h := array_foldlM_correct or2 Bool.or (fun hg ha hb run => or2_correct hg ha hb run)
    a.bits 0 hg ha (Nat.lt_of_lt_of_le (by decide : 0 < 2) hg.size_ge_two) run
  refine ⟨h.good,h.grows,h.bound,?_⟩
  intro values hv
  have hz : values 0 = false := hv 0 (.const false) h.good.zero
  rw [h.correct values hv,hz,foldl_or_any]
  simp only [Bool.false_or,any_bitsValue,busWord_toNat_of_le a.width a values (Nat.le_refl _)]

/-- Bus bits enumerated by the Word IR evaluator are exactly the stored wires. -/
theorem busWord_bits (a : Bus) (values : Wire → Bool) :
    (List.range a.width).map (busWord a.width a values).getLsbD = a.bits.toList.map values := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hiw : i < a.width := by simpa using hi
    have hib : i < a.bits.size := by simpa [Bus.bits] using hiw
    simp only [List.getElem_map,List.getElem_range,Array.getElem_toList]
    rw [busWord_bit a.width a values rfl i hiw,getElem!_pos a.bits i hib]

@[simp] theorem singleton_width (wire : Wire) : (Bus.ofArray #[wire]).width = 1 := rfl

theorem singleton_bounded (wire : Wire) {limit : Nat} (hw : wire < limit) :
    Bounded limit (Bus.ofArray #[wire]).bits.toList := by
  intro w h
  have he : w = wire := by simpa using h
  subst w
  exact hw

@[simp] theorem singleton_value (wire : Wire) (values : Wire → Bool) :
    busWord 1 (Bus.ofArray #[wire]) values = BitVec.ofNat 1 (boolNat (values wire)) := by
  rfl

/-- A one-bit condition's first wire is precisely its nonzero test. -/
theorem oneBit_condition (a : Bus) (values : Wire → Bool) (hw : a.width = 1) :
    values a.bits[0]! = ((busWord 1 a values).toNat != 0) := by
  rw [← busWord_bit 1 a values hw 0 (by decide),← BitVec.testBit_toNat]
  have hbound : (busWord 1 a values).toNat < 2 := (busWord 1 a values).isLt
  have hcases : (busWord 1 a values).toNat = 0 ∨ (busWord 1 a values).toNat = 1 := by omega
  rcases hcases with h | h <;> simp [h]

theorem equal_run (a b : Bus) (before : Builder) :
    equal a b before =
      match binary xor2 a b before with
      | .error e => Except.error e
      | .ok (difference,mid) =>
        match anyBit difference mid with
        | .error e => Except.error e
        | .ok (nonzero,last) => inv nonzero last := by
  simp only [equal,Bind.bind,StateT.bind,Functor.map,StateT.map,Pure.pure,StateT.pure]
  cases binary xor2 a b before with
  | error e => rfl
  | ok p =>
    rcases p with ⟨difference,mid⟩
    simp only [Except.bind,Except.pure]
    cases anyBit difference mid with
    | error e => rfl
    | ok p => cases p; rfl

/-- The actual XOR/reduce/invert equality implementation compares original buses. -/
theorem equal_correct (a b : Bus) {before after : Builder} {out : Wire}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : equal a b before = .ok (out,after)) :
    Emission before after out (fun values =>
      decide (busWord (max a.width b.width) a values = busWord (max a.width b.width) b values)) := by
  rw [equal_run] at run
  cases hx : binary xor2 a b before with
  | error e => simp [hx] at run
  | ok p =>
    rcases p with ⟨difference,mid⟩
    simp only [hx] at run
    have hd := binary_xor_correct a b hg ha hb hx
    cases hn : anyBit difference mid with
    | error e => simp [hn] at run
    | ok p =>
      rcases p with ⟨nonzero,last⟩
      simp only [hn] at run
      have hnon := anyBit_correct difference hd.good hd.bounds hn
      have hi := inv_correct hnon.good hnon.bound run
      refine ⟨hi.good,hd.grows.trans (hnon.grows.trans hi.grows),hi.bound,?_⟩
      intro values hv
      have hnval := hnon.correct values (Realizes.prefix hi.grows hv)
      have hdval := hd.correct values (Realizes.prefix (hnon.grows.trans hi.grows) hv)
      rw [busWord_toNat_of_le difference.width difference values (Nat.le_refl _)] at hnval
      rw [← busWord_toNat_of_le (max a.width b.width) difference values (Nat.le_of_eq hd.width_eq),hdval] at hnval
      rw [hi.correct values hv,hnval]
      have hzero : ((busWord (max a.width b.width) a values ^^^
          busWord (max a.width b.width) b values).toNat = 0) ↔
          busWord (max a.width b.width) a values = busWord (max a.width b.width) b values := by
        constructor
        · intro h
          apply BitVec.xor_eq_zero_iff.mp
          apply BitVec.eq_of_toNat_eq
          simpa using h
        · intro h
          rw [h]
          simp
      simp only [ne_eq,hzero,decide_not,Bool.not_not]

def reduceCell (op : WordIR.Reduction) (acc wire : Wire) : Build Wire :=
  match op with | .all => and2 acc wire | .any => or2 acc wire | .parity => xor2 acc wire

def reduceBool (op : WordIR.Reduction) (acc bit : Bool) : Bool :=
  match op with | .all => acc && bit | .any => acc || bit | .parity => acc ^^ bit

def reduceInitial (op : WordIR.Reduction) : Wire := if op == .all then 1 else 0

theorem reduceCell_correct (op : WordIR.Reduction) {before after : Builder} {a b out : Wire}
    (hg : Good before) (ha : a < before.circuit.nodes.size) (hb : b < before.circuit.nodes.size)
    (run : reduceCell op a b before = .ok (out,after)) :
    Emission before after out (fun values => reduceBool op (values a) (values b)) := by
  cases op with
  | all => exact and2_correct hg ha hb run
  | any => exact or2_correct hg ha hb run
  | parity => exact xor2_correct hg ha hb run

theorem compileReduce_eq (op : WordIR.Reduction) (a : Bus) :
    Synth.compileReduce op a = (do
      let result ← a.bits.foldlM (reduceCell op) (reduceInitial op)
      pure (Bus.ofArray #[result])) := by
  cases op <;> simp [Synth.compileReduce,reduceCell,reduceInitial,
    bind_pure_comp,Array.forIn_yield_eq_foldlM]

theorem compileReduce_run (op : WordIR.Reduction) (a : Bus) (before : Builder) :
    Synth.compileReduce op a before =
      match (a.bits.foldlM (reduceCell op) (reduceInitial op)) before with
      | .error e => Except.error e
      | .ok (out,after) => Except.ok (Bus.ofArray #[out],after) := by
  rw [compileReduce_eq]
  simp only [run_bind,run_pure]
  cases (a.bits.foldlM (reduceCell op) (reduceInitial op)) before with
  | error e => rfl
  | ok p => cases p; rfl

def reduceBitsMeaning (op : WordIR.Reduction) (bits : List Bool) : Bool :=
  match op with
  | .all => bits.all id
  | .any => bits.any id
  | .parity => bits.foldl Bool.xor false

/-- All three production reductions are proved, including empty bus behavior. -/
theorem compileReduce_correct (op : WordIR.Reduction) (a : Bus)
    {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (run : Synth.compileReduce op a before = .ok (out,after)) :
    BusEmission before after out 1 (fun values => BitVec.ofNat 1
      (boolNat (reduceBitsMeaning op (a.bits.toList.map values)))) := by
  have hinit : reduceInitial op < before.circuit.nodes.size := by
    cases op with
    | all => exact Nat.lt_of_lt_of_le (by decide : 1 < 2) hg.size_ge_two
    | any => exact Nat.lt_of_lt_of_le (by decide : 0 < 2) hg.size_ge_two
    | parity => exact Nat.lt_of_lt_of_le (by decide : 0 < 2) hg.size_ge_two
  rw [compileReduce_run] at run
  cases hr : (a.bits.foldlM (reduceCell op) (reduceInitial op)) before with
  | error e => rw [hr] at run; contradiction
  | ok p =>
    rcases p with ⟨result,finish⟩
    simp only [hr] at run
    cases run
    have h := array_foldlM_correct (reduceCell op) (reduceBool op)
      (fun hg ha hb run => reduceCell_correct op hg ha hb run) a.bits (reduceInitial op) hg ha hinit hr
    refine ⟨h.good,h.grows,singleton_bounded result h.bound,rfl,?_⟩
    intro values hv
    have hz : values 0 = false := hv 0 (.const false) h.good.zero
    have ho : values 1 = true := hv 1 (.const true) h.good.one
    rw [singleton_value,h.correct values hv]
    cases op with
    | all =>
      change BitVec.ofNat 1 (boolNat ((a.bits.toList.map values).foldl Bool.and (values 1))) =
        BitVec.ofNat 1 (boolNat ((a.bits.toList.map values).all id))
      rw [ho,foldl_and_all]
      rfl
    | any =>
      change BitVec.ofNat 1 (boolNat ((a.bits.toList.map values).foldl Bool.or (values 0))) =
        BitVec.ofNat 1 (boolNat ((a.bits.toList.map values).any id))
      rw [hz,foldl_or_any]
      rfl
    | parity =>
      change BitVec.ofNat 1 (boolNat ((a.bits.toList.map values).foldl Bool.xor (values 0))) =
        BitVec.ofNat 1 (boolNat ((a.bits.toList.map values).foldl Bool.xor false))
      rw [hz]

end LeanEDA.BackendBitwiseProofs
