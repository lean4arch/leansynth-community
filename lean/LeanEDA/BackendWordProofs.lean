import LeanEDA.DagEvalProofs
import LeanEDA.WordRefinement

/-!
Refinement of the word programs in the executable NAND builder. These results
use the actual `Backend.wordOps` cells, actual state monad execution, and actual
`Backend.Circuit.nodes`. Successful execution preserves the sharing/topology
invariant and computes the Boolean interpretation for every graph valuation.
-/
namespace LeanEDA.BackendWordProofs
open Backend DagProofs BitPrograms

/-- Every wire in a little-endian bus/list is an existing graph reference. -/
def Bounded (bound : Nat) (wires : List Wire) : Prop :=
  ∀ w ∈ wires, w < bound

theorem Bounded.mono {before after : Nat} (hle : before ≤ after)
    {ws : List Wire} (h : Bounded before ws) : Bounded after ws := by
  intro w hw
  exact Nat.lt_of_lt_of_le (h w hw) hle

theorem Bounded.tail {bound : Nat} {w : Wire} {ws : List Wire}
    (h : Bounded bound (w::ws)) : Bounded bound ws := by
  intro x hx
  exact h x (List.mem_cons_of_mem w hx)

theorem Bounded.head {bound : Nat} {w : Wire} {ws : List Wire}
    (h : Bounded bound (w::ws)) : w < bound := h w (List.mem_cons_self)

@[simp] theorem wordOps_fullAdder : wordOps.fullAdder = wordFullAdder := rfl
@[simp] theorem wordOps_lessStep : wordOps.lessStep = wordLessStep := rfl
@[simp] theorem wordOps_mux : wordOps.mux = mux := rfl

theorem wordFullAdder_run (builder : Builder) (a b c : Wire) :
    wordFullAdder a b c builder =
      match gate (sumTemplate (atom a) (atom b) (atom c)) builder with
      | .error e => Except.error e
      | .ok (sum, mid) =>
        match gate (carryTemplate (atom a) (atom b) (atom c)) mid with
        | .error e => Except.error e
        | .ok (carry, after) => Except.ok ((sum,carry), after) := by
  simp only [wordFullAdder, run_bind, run_map, run_pure]
  cases gate (sumTemplate (atom a) (atom b) (atom c)) builder with
  | error e => rfl
  | ok p =>
    rcases p with ⟨sum,mid⟩
    dsimp only
    cases gate (carryTemplate (atom a) (atom b) (atom c)) mid with
    | error e => rfl
    | ok p => cases p; rfl

theorem ripple_cons_run (builder : Builder) (a b carry : Wire) (as bs : List Wire) :
    rippleM wordOps (a::as) (b::bs) carry builder =
      match wordFullAdder a b carry builder with
      | .error e => Except.error e
      | .ok ((sum,next), mid) =>
        match rippleM wordOps as bs next mid with
        | .error e => Except.error e
        | .ok ((tail,last), after) => Except.ok ((sum::tail,last),after) := by
  simp only [rippleM, wordOps_fullAdder, Bind.bind, StateT.bind, Functor.map, StateT.map, Pure.pure, StateT.pure]
  cases wordFullAdder a b carry builder with
  | error e => rfl
  | ok p =>
    rcases p with ⟨⟨sum,next⟩,mid⟩
    simp only [Except.bind, Except.pure]
    cases hr : rippleM wordOps as bs next mid with
    | error e => rfl
    | ok p =>
      rcases p with ⟨⟨tail,last⟩,after⟩
      rfl

theorem less_cons_run (builder : Builder) (a b previous : Wire) (as bs : List Wire) :
    lessM wordOps (a::as) (b::bs) previous builder =
      match wordLessStep a b previous builder with
      | .error e => Except.error e
      | .ok (next,mid) => lessM wordOps as bs next mid := by
  simp only [lessM, wordOps_lessStep, run_bind]
  cases wordLessStep a b previous builder with
  | error e => rfl
  | ok p => cases p; rfl

theorem select_cons_run (builder : Builder) (s a b : Wire) (as bs : List Wire) :
    selectM wordOps s (a::as) (b::bs) builder =
      match mux s a b builder with
      | .error e => Except.error e
      | .ok (bit,mid) =>
        match selectM wordOps s as bs mid with
        | .error e => Except.error e
        | .ok (tail,after) => Except.ok (bit::tail,after) := by
  simp only [selectM, wordOps_mux, Bind.bind, StateT.bind, Functor.map, StateT.map, Pure.pure, StateT.pure]
  cases mux s a b builder with
  | error e => rfl
  | ok p =>
    rcases p with ⟨bit,mid⟩
    simp only [Except.bind, Except.pure]
    cases hr : selectM wordOps s as bs mid with
    | error e => rfl
    | ok p =>
      rcases p with ⟨tail,after⟩
      rfl

structure PairEmission (before after : Builder) (out : Wire × Wire)
    (meaning : (Wire → Bool) → Bool × Bool) : Prop where
  good : Good after
  grows : Prefix before.circuit.nodes after.circuit.nodes
  firstBound : out.1 < after.circuit.nodes.size
  secondBound : out.2 < after.circuit.nodes.size
  correct : ∀ values, Realizes after.circuit.nodes values →
    (values out.1, values out.2) = meaning values

theorem wordFullAdder_correct {before after : Builder} {a b c : Wire} {out : Wire × Wire}
    (hg : Good before) (ha : a < before.circuit.nodes.size)
    (hb : b < before.circuit.nodes.size) (hc : c < before.circuit.nodes.size)
    (run : wordFullAdder a b c before = .ok (out,after)) :
    PairEmission before after out (fun v => boolOps.fullAdder (v a) (v b) (v c)) := by
  rw [wordFullAdder_run] at run
  cases hs : gate (sumTemplate (atom a) (atom b) (atom c)) before with
  | error error => simp [hs] at run
  | ok result =>
    rcases result with ⟨sum,mid⟩
    simp only [hs] at run
    have hsum := gate_correct (sumTemplate (atom a) (atom b) (atom c)) hg
      ⟨⟨bound_atom ha, bound_atom hb⟩,bound_atom hc⟩ hs
    have ha' := Nat.lt_of_lt_of_le ha hsum.grows.size_le
    have hb' := Nat.lt_of_lt_of_le hb hsum.grows.size_le
    have hc' := Nat.lt_of_lt_of_le hc hsum.grows.size_le
    cases hn : gate (carryTemplate (atom a) (atom b) (atom c)) mid with
    | error error => simp [hn] at run
    | ok result =>
      rcases result with ⟨next,last⟩
      simp only [hn] at run
      cases run
      have hnext := gate_correct (carryTemplate (atom a) (atom b) (atom c)) hsum.good
        ⟨⟨bound_atom ha',bound_atom hb'⟩,⟨⟨bound_atom ha',bound_atom hb'⟩,bound_atom hc'⟩⟩ hn
      refine ⟨hnext.good, hsum.grows.trans hnext.grows,
        Nat.lt_of_lt_of_le hsum.bound hnext.grows.size_le, hnext.bound, ?_⟩
      intro values hv
      have hv' := Realizes.prefix hnext.grows hv
      have h₁ := hsum.correct values hv'
      have h₂ := hnext.correct values hv
      simp only [WordRefinement.sumTemplate_eval, WordRefinement.carryTemplate_eval,
        atom_eval hnext.good hv] at h₁ h₂
      change (values sum,values next) = _
      change (values sum,values next) =
        ((values a ^^ values b) ^^ values c,
         (values a && values b) || ((values a ^^ values b) && values c))
      exact Prod.ext h₁ h₂

theorem wordLessStep_correct {before after : Builder} {a b c out : Wire}
    (hg : Good before) (ha : a < before.circuit.nodes.size)
    (hb : b < before.circuit.nodes.size) (hc : c < before.circuit.nodes.size)
    (run : wordLessStep a b c before = .ok (out,after)) :
    Emission before after out (fun v => boolOps.lessStep (v a) (v b) (v c)) := by
  have h := gate_correct (lessTemplate (atom a) (atom b) (atom c)) hg
    ⟨⟨bound_atom ha,bound_atom hb⟩,⟨⟨bound_atom ha,bound_atom hb⟩,bound_atom hc⟩⟩ run
  refine ⟨h.good,h.grows,h.bound,?_⟩
  intro values hv
  have hc := h.correct values hv
  simpa only [WordRefinement.lessTemplate_eval, atom_eval h.good hv] using hc

structure RippleEmission (before after : Builder) (as bs : List Wire) (cin : Wire)
    (out : List Wire) (carry : Wire) : Prop where
  good : Good after
  grows : Prefix before.circuit.nodes after.circuit.nodes
  bounds : Bounded after.circuit.nodes.size out
  carryBound : carry < after.circuit.nodes.size
  length : out.length = as.length
  correct : ∀ values, Realizes after.circuit.nodes values →
    (out.map values, values carry) =
      rippleM boolOps (as.map values) (bs.map values) (values cin)

theorem ripple_correct (as bs : List Wire) (cin : Wire) {before after : Builder}
    {out : List Wire} {carry : Wire}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size as)
    (hb : Bounded before.circuit.nodes.size bs) (hc : cin < before.circuit.nodes.size)
    (hlen : as.length = bs.length)
    (run : rippleM wordOps as bs cin before = .ok ((out,carry),after)) :
    RippleEmission before after as bs cin out carry := by
  induction as generalizing bs cin before after out carry with
  | nil =>
    cases bs with
    | cons b bs => simp at hlen
    | nil =>
      simp only [rippleM, run_pure] at run
      cases run
      refine ⟨hg, Prefix.refl _, ?_, hc, rfl, ?_⟩
      · intro w hw; simp at hw
      · intro values hv; rfl
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      rw [ripple_cons_run] at run
      cases hc₁ : wordFullAdder a b cin before with
      | error e => simp [hc₁] at run
      | ok pair =>
        rcases pair with ⟨⟨sum,next⟩,mid⟩
        simp only [hc₁] at run
        have hcell := wordFullAdder_correct hg ha.head hb.head hc hc₁
        cases hr : rippleM wordOps as bs next mid with
        | error e => simp [hr] at run
        | ok pair =>
          rcases pair with ⟨⟨tail,last⟩,finish⟩
          simp only [hr] at run
          cases run
          have ht := ih bs next hcell.good (ha.tail.mono hcell.grows.size_le)
            (hb.tail.mono hcell.grows.size_le) hcell.secondBound (Nat.succ.inj hlen) hr
          refine ⟨ht.good,hcell.grows.trans ht.grows,?_,ht.carryBound,?_,?_⟩
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · exact Nat.lt_of_lt_of_le hcell.firstBound ht.grows.size_le
            · exact ht.bounds w hw
          · simpa using congrArg Nat.succ ht.length
          · intro values hv
            have hv' := Realizes.prefix ht.grows hv
            have hvCell := hcell.correct values hv'
            have hs : values sum = ((values a ^^ values b) ^^ values cin) := congrArg Prod.fst hvCell
            have hn : values next = ((values a && values b) || ((values a ^^ values b) && values cin)) := congrArg Prod.snd hvCell
            have hvTail := ht.correct values hv
            simpa only [List.map_cons, WordRefinement.ripple_cons, hs, hn] using
              congrArg (fun p : List Bool × Bool => (values sum :: p.1,p.2)) hvTail

theorem less_correct (as bs : List Wire) (previous : Wire) {before after : Builder}
    {out : Wire} (hg : Good before) (ha : Bounded before.circuit.nodes.size as)
    (hb : Bounded before.circuit.nodes.size bs) (hc : previous < before.circuit.nodes.size)
    (hlen : as.length = bs.length)
    (run : lessM wordOps as bs previous before = .ok (out,after)) :
    Emission before after out (fun values =>
      lessM boolOps (as.map values) (bs.map values) (values previous)) := by
  induction as generalizing bs previous before after out with
  | nil =>
    cases bs with
    | cons b bs => simp at hlen
    | nil =>
      simp only [lessM, run_pure] at run
      cases run
      exact ⟨hg,Prefix.refl _,hc,fun _ _ => rfl⟩
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      rw [less_cons_run] at run
      cases hs : wordLessStep a b previous before with
      | error e => simp [hs] at run
      | ok pair =>
        rcases pair with ⟨next,mid⟩
        simp only [hs] at run
        have hcell := wordLessStep_correct hg ha.head hb.head hc hs
        have ht := ih bs next hcell.good (ha.tail.mono hcell.grows.size_le)
          (hb.tail.mono hcell.grows.size_le) hcell.bound (Nat.succ.inj hlen) run
        refine ⟨ht.good,hcell.grows.trans ht.grows,ht.bound,?_⟩
        intro values hv
        have hc := hcell.correct values (Realizes.prefix ht.grows hv)
        have hnext : values next = ((!values a && values b) || (!(values a ^^ values b) && values previous)) := hc
        simpa only [List.map_cons, WordRefinement.less_cons, hnext] using ht.correct values hv

structure SelectEmission (before after : Builder) (select : Wire) (as bs out : List Wire) : Prop where
  good : Good after
  grows : Prefix before.circuit.nodes after.circuit.nodes
  bounds : Bounded after.circuit.nodes.size out
  length : out.length = as.length
  correct : ∀ values, Realizes after.circuit.nodes values →
    out.map values = selectM boolOps (values select) (as.map values) (bs.map values)

theorem select_correct (select : Wire) (as bs : List Wire) {before after : Builder}
    {out : List Wire} (hg : Good before) (hs : select < before.circuit.nodes.size)
    (ha : Bounded before.circuit.nodes.size as) (hb : Bounded before.circuit.nodes.size bs)
    (hlen : as.length = bs.length)
    (run : selectM wordOps select as bs before = .ok (out,after)) :
    SelectEmission before after select as bs out := by
  induction as generalizing bs before after out with
  | nil =>
    cases bs with
    | cons b bs => simp at hlen
    | nil =>
      simp only [selectM,run_pure] at run
      cases run
      refine ⟨hg,Prefix.refl _,?_,rfl,?_⟩
      · intro w hw; simp at hw
      · intro _ _; rfl
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      rw [select_cons_run] at run
      cases hm : mux select a b before with
      | error e => simp [hm] at run
      | ok pair =>
        rcases pair with ⟨bit,mid⟩
        simp only [hm] at run
        have hcell := mux_correct hg hs ha.head hb.head hm
        cases hr : selectM wordOps select as bs mid with
        | error e => simp [hr] at run
        | ok pair =>
          rcases pair with ⟨tail,finish⟩
          simp only [hr] at run
          cases run
          have ht := ih bs hcell.good (Nat.lt_of_lt_of_le hs hcell.grows.size_le)
            (ha.tail.mono hcell.grows.size_le) (hb.tail.mono hcell.grows.size_le)
            (Nat.succ.inj hlen) hr
          refine ⟨ht.good,hcell.grows.trans ht.grows,?_,?_,?_⟩
          · intro w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · exact Nat.lt_of_lt_of_le hcell.bound ht.grows.size_le
            · exact ht.bounds w hw
          · simpa using congrArg Nat.succ ht.length
          · intro values hv
            have hm := hcell.correct values (Realizes.prefix ht.grows hv)
            have hr := ht.correct values hv
            simpa only [List.map_cons,WordRefinement.select_cons,hm] using congrArg (values bit :: ·) hr

/-- The actual stateful builder computes modular addition at every width. -/
theorem ripple_value_correct (as bs : List Wire) (cin : Wire) {before after : Builder}
    {out : List Wire} {carry : Wire}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size as)
    (hb : Bounded before.circuit.nodes.size bs) (hc : cin < before.circuit.nodes.size)
    (hlen : as.length = bs.length)
    (run : rippleM wordOps as bs cin before = .ok ((out,carry),after))
    (values : Wire → Bool) (hv : Realizes after.circuit.nodes values) :
    BitVec.ofNat as.length (bitsValue (out.map values)) =
      BitVec.ofNat as.length (bitsValue (as.map values)) +
      BitVec.ofNat as.length (bitsValue (bs.map values)) +
      BitVec.ofNat as.length (boolNat (values cin)) := by
  have h := (ripple_correct as bs cin hg ha hb hc hlen run).correct values hv
  have h' := congrArg Prod.fst h
  dsimp only at h'
  rw [h']
  have hm := WordRefinement.ripple_value (as.map values) (bs.map values) (values cin)
    (by simpa using hlen)
  simp only [List.length_map] at hm
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, ← hm]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat, Nat.add_mod, Nat.mul_mod]

theorem less_value_correct (as bs : List Wire) {before after : Builder} {out : Wire}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size as)
    (hb : Bounded before.circuit.nodes.size bs) (hlen : as.length = bs.length)
    (run : lessM wordOps as bs 0 before = .ok (out,after))
    (values : Wire → Bool) (hv : Realizes after.circuit.nodes values) :
    values out = decide (bitsValue (as.map values) < bitsValue (bs.map values)) := by
  have h := less_correct as bs 0 hg ha hb (by exact Nat.lt_of_lt_of_le (by decide : 0 < 2) hg.size_ge_two) hlen run
  have hz : values 0 = false := hv 0 (.const false) h.good.zero
  rw [h.correct values hv,hz]
  exact WordRefinement.less_unsigned _ _ (by simpa using hlen)

theorem select_value_correct (select : Wire) (as bs : List Wire) {before after : Builder}
    {out : List Wire} (hg : Good before) (hs : select < before.circuit.nodes.size)
    (ha : Bounded before.circuit.nodes.size as) (hb : Bounded before.circuit.nodes.size bs)
    (hlen : as.length = bs.length)
    (run : selectM wordOps select as bs before = .ok (out,after))
    (values : Wire → Bool) (hv : Realizes after.circuit.nodes values) :
    out.map values = if values select then as.map values else bs.map values := by
  rw [(select_correct select as bs hg hs ha hb hlen run).correct values hv]
  exact WordRefinement.select_value _ _ _ (by simpa using hlen)

@[simp] theorem bits_ofArray (xs : Array Wire) : (Bus.ofArray xs).bits = xs := rfl
@[simp] theorem width_ofArray (xs : Array Wire) : (Bus.ofArray xs).width = xs.size := rfl
@[simp] theorem bits_length (b : Bus) : b.bits.toList.length = b.width := by
  simp [Bus.bits]
@[simp] theorem resize_width (b : Bus) (width : Nat) : (resize b width).width = width := by
  simp [resize]

/-- Extending a bus only introduces the already valid constant-zero wire. -/
theorem resize_bounded (b : Bus) (width : Nat) {limit : Nat}
    (hb : Bounded limit b.bits.toList) (hzero : 0 < limit) :
    Bounded limit (resize b width).bits.toList := by
  intro wire hw
  simp only [resize,bits_ofArray,Array.toList_map,List.mem_map] at hw
  obtain ⟨i,_,rfl⟩ := hw
  cases hi : b.bits[i]? with
  | none => simpa [hi] using hzero
  | some w =>
    have hm : w ∈ b.bits.toList := by simpa using Array.mem_of_getElem? hi
    simpa [hi] using hb w hm

/-- Read a bus at an explicit target width, without dependent casts. -/
def busWord (width : Nat) (bus : Bus) (values : Wire → Bool) : BitVec width :=
  BitVec.ofNat width (bitsValue (bus.bits.toList.map values))

@[simp] theorem busWord_own_width (bus : Bus) (values : Wire → Bool) :
    busWord bus.width bus values = bus.value values := rfl

structure BusEmission (before after : Builder) (out : Bus) (width : Nat)
    (meaning : (Wire → Bool) → BitVec width) : Prop where
  good : Good after
  grows : Prefix before.circuit.nodes after.circuit.nodes
  bounds : Bounded after.circuit.nodes.size out.bits.toList
  width_eq : out.width = width
  correct : ∀ values, Realizes after.circuit.nodes values → busWord width out values = meaning values

/-- Width-transport form of the arithmetic theorem for dependent bus clients. -/
theorem ripple_value_at (width : Nat) (as bs : List Wire) (cin : Wire)
    {before after : Builder} {out : List Wire} {carry : Wire}
    (hw : width = as.length)
    (hg : Good before) (ha : Bounded before.circuit.nodes.size as)
    (hb : Bounded before.circuit.nodes.size bs) (hc : cin < before.circuit.nodes.size)
    (hlen : as.length = bs.length)
    (run : rippleM wordOps as bs cin before = .ok ((out,carry),after))
    (values : Wire → Bool) (hv : Realizes after.circuit.nodes values) :
    BitVec.ofNat width (bitsValue (out.map values)) =
      BitVec.ofNat width (bitsValue (as.map values)) +
      BitVec.ofNat width (bitsValue (bs.map values)) +
      BitVec.ofNat width (boolNat (values cin)) := by
  subst width
  exact ripple_value_correct as bs cin hg ha hb hc hlen run values hv

theorem add_run (a b : Bus) (cin : Wire) (before : Builder) :
    add a b cin before =
      match rippleM wordOps (resize a (max a.width b.width)).bits.toList
          (resize b (max a.width b.width)).bits.toList cin before with
      | .error e => Except.error e
      | .ok ((out,_),after) => Except.ok (Bus.ofArray out.toArray,after) := by
  simp only [add, Bind.bind, StateT.bind, Functor.map, StateT.map, Pure.pure, StateT.pure]
  cases rippleM wordOps (resize a (max a.width b.width)).bits.toList
      (resize b (max a.width b.width)).bits.toList cin before with
  | error e => rfl
  | ok p => rcases p with ⟨⟨out,carry⟩,after⟩; rfl

theorem select_run (select : Wire) (a b : Bus) (before : Builder) :
    Backend.select select a b before =
      match selectM wordOps select (resize a (max a.width b.width)).bits.toList
          (resize b (max a.width b.width)).bits.toList before with
      | .error e => Except.error e
      | .ok (out,after) => Except.ok (Bus.ofArray out.toArray,after) := by
  simp only [Backend.select, Bind.bind, StateT.bind, Functor.map, StateT.map, Pure.pure, StateT.pure]
  cases selectM wordOps select (resize a (max a.width b.width)).bits.toList
      (resize b (max a.width b.width)).bits.toList before with
  | error e => rfl
  | ok p => rcases p with ⟨out,after⟩; rfl

/-- The actual public adder, including its resizing and bus construction.
    Operands are described after the actual zero-extension/truncation function. -/
theorem add_correct (a b : Bus) (cin : Wire) {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList) (hc : cin < before.circuit.nodes.size)
    (run : add a b cin before = .ok (out,after)) :
    BusEmission before after out (max a.width b.width) (fun values =>
      busWord (max a.width b.width) (resize a (max a.width b.width)) values +
      busWord (max a.width b.width) (resize b (max a.width b.width)) values +
      BitVec.ofNat (max a.width b.width) (boolNat (values cin))) := by
  have hz : 0 < before.circuit.nodes.size :=
    Nat.lt_of_lt_of_le (by decide : 0 < 2) hg.size_ge_two
  have hab := resize_bounded a (max a.width b.width) ha hz
  have hbb := resize_bounded b (max a.width b.width) hb hz
  have hlen : (resize a (max a.width b.width)).bits.toList.length =
      (resize b (max a.width b.width)).bits.toList.length := by simp
  rw [add_run] at run
  cases hr : rippleM wordOps (resize a (max a.width b.width)).bits.toList
      (resize b (max a.width b.width)).bits.toList cin before with
  | error e => simp [hr] at run
  | ok result =>
    rcases result with ⟨⟨outBits,carry⟩,finish⟩
    simp only [hr] at run
    cases run
    have hp := ripple_correct _ _ cin hg hab hbb hc hlen hr
    refine ⟨hp.good,hp.grows,?_,?_,?_⟩
    · simpa using hp.bounds
    · simpa using hp.length
    · intro values hv
      simpa only [busWord,bits_ofArray,List.toList_toArray] using
        ripple_value_at (max a.width b.width) _ _ cin (by simp) hg hab hbb hc hlen hr values hv

/-- The public unsigned comparator is the proved shared comparison program. -/
theorem less_bus_correct (a b : Bus) {before after : Builder} {out : Wire}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : less a b before = .ok (out,after)) :
    Emission before after out (fun values =>
      decide (bitsValue ((resize a (max a.width b.width)).bits.toList.map values) <
        bitsValue ((resize b (max a.width b.width)).bits.toList.map values))) := by
  have hz : 0 < before.circuit.nodes.size :=
    Nat.lt_of_lt_of_le (by decide : 0 < 2) hg.size_ge_two
  have hab := resize_bounded a (max a.width b.width) ha hz
  have hbb := resize_bounded b (max a.width b.width) hb hz
  have hlen : (resize a (max a.width b.width)).bits.toList.length =
      (resize b (max a.width b.width)).bits.toList.length := by simp
  have hp := less_correct _ _ 0 hg hab hbb hz hlen run
  refine ⟨hp.good,hp.grows,hp.bound,?_⟩
  intro values hv
  exact less_value_correct _ _ hg hab hbb hlen run values hv

/-- The public vector MUX, including resizing and the concrete result bus. -/
theorem select_bus_correct (select : Wire) (a b : Bus) {before after : Builder} {out : Bus}
    (hg : Good before) (hs : select < before.circuit.nodes.size)
    (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : Backend.select select a b before = .ok (out,after)) :
    BusEmission before after out (max a.width b.width) (fun values =>
      if values select then busWord (max a.width b.width) (resize a (max a.width b.width)) values
      else busWord (max a.width b.width) (resize b (max a.width b.width)) values) := by
  have hz : 0 < before.circuit.nodes.size :=
    Nat.lt_of_lt_of_le (by decide : 0 < 2) hg.size_ge_two
  have hab := resize_bounded a (max a.width b.width) ha hz
  have hbb := resize_bounded b (max a.width b.width) hb hz
  have hlen : (resize a (max a.width b.width)).bits.toList.length =
      (resize b (max a.width b.width)).bits.toList.length := by simp
  rw [select_run] at run
  cases hr : selectM wordOps select (resize a (max a.width b.width)).bits.toList
      (resize b (max a.width b.width)).bits.toList before with
  | error e => simp [hr] at run
  | ok result =>
    rcases result with ⟨outBits,finish⟩
    simp only [hr] at run
    cases run
    have hp := select_correct _ _ _ hg hs hab hbb hlen hr
    refine ⟨hp.good,hp.grows,?_,?_,?_⟩
    · simpa using hp.bounds
    · simpa using hp.length
    · intro values hv
      have hs := select_value_correct _ _ _ hg hs hab hbb hlen hr values hv
      simp only [busWord,bits_ofArray,List.toList_toArray,hs]
      cases values select <;> rfl

/-- The proven word result is valid under the actual production evaluator. -/
theorem BusEmission.evaluate_correct {before after : Builder} {out : Bus} {width : Nat}
    {meaning : (Wire → Bool) → BitVec width}
    (h : BusEmission before after out width meaning) (inputs states : Array Bool) :
    busWord width out (arrayValues (evaluate after.circuit inputs states)) =
      meaning (arrayValues (evaluate after.circuit inputs states)) :=
  h.correct _ (evaluate_realizes _ _ _ h.good.topological)

end LeanEDA.BackendWordProofs
