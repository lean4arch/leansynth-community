import LeanEDA.BackendWordEvalProofs

/-! Numeric semantics of the actual bus resize implementation. These lemmas
connect zero extension/truncation to BitVec and remove intermediate resized
operands from the public backend arithmetic correctness statements. -/
namespace LeanEDA.BackendBusProofs

open Backend DagProofs BackendWordProofs

theorem ofBoolListLE_toNat (bits : List Bool) :
    (BitVec.ofBoolListLE bits).toNat = bitsValue bits := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
    simp only [BitVec.ofBoolListLE, BitVec.toNat_concat, bitsValue, ih]
    cases bit <;> simp [boolNat, Nat.mul_comm, Nat.add_comm]

theorem bitsValue_testBit (bits : List Bool) (i : Nat) :
    (bitsValue bits).testBit i = bits.getD i false := by
  rw [← ofBoolListLE_toNat]
  exact BitVec.getLsb_ofBoolListLE

theorem busWord_getLsbD (width : Nat) (bus : Bus) (values : Wire → Bool) (i : Nat) :
    (busWord width bus values).getLsbD i =
      (decide (i < width) && (bus.bits.toList.map values).getD i false) := by
  simp only [busWord, BitVec.getLsbD_ofNat, bitsValue_testBit]

theorem resize_bit_value (width : Nat) (bus : Bus) (values : Wire → Bool)
    (hzero : values 0 = false) (i : Nat) (hi : i < width) :
    ((resize bus width).bits.toList.map values).getD i false =
      (bus.bits.toList.map values).getD i false := by
  simp only [resize, bits_ofArray, List.getD_eq_getElem?_getD,
    List.getElem?_map, Array.getElem?_toList, Array.getElem?_map,
    Array.getElem?_range, if_pos hi, Option.map_some, Option.getD_some]
  cases h : bus.bits[i]? <;> simp [h, hzero]

/-- Zero extension and truncation preserve the value at the requested width.
    Wire zero is the backend's dedicated false constant. -/
theorem busWord_resize (width : Nat) (bus : Bus) (values : Wire → Bool)
    (hzero : values 0 = false) :
    busWord width (resize bus width) values = busWord width bus values := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [busWord_getLsbD, hi, decide_true, Bool.true_and]
  exact resize_bit_value width bus values hzero i hi

theorem bitsValue_bus_lt (bus : Bus) (values : Wire → Bool) :
    bitsValue (bus.bits.toList.map values) < 2 ^ bus.width := by
  simpa only [ofBoolListLE_toNat, List.length_map, bits_length] using
    (BitVec.ofBoolListLE (bus.bits.toList.map values)).isLt

theorem busWord_toNat_of_le (width : Nat) (bus : Bus) (values : Wire → Bool)
    (hw : bus.width ≤ width) :
    (busWord width bus values).toNat = bitsValue (bus.bits.toList.map values) := by
  simp only [busWord, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (bitsValue_bus_lt bus values)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hw))

/-- Zero extension also preserves the untruncated natural-number value. -/
theorem resize_bitsValue_of_le (width : Nat) (bus : Bus) (values : Wire → Bool)
    (hzero : values 0 = false) (hw : bus.width ≤ width) :
    bitsValue ((resize bus width).bits.toList.map values) =
      bitsValue (bus.bits.toList.map values) := by
  rw [← busWord_toNat_of_le width (resize bus width) values (by simp),
    busWord_resize width bus values hzero, busWord_toNat_of_le width bus values hw]

/-- Actual backend addition computes modular addition of the original buses. -/
theorem add_bus_correct (a b : Bus) (cin : Wire) {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList) (hc : cin < before.circuit.nodes.size)
    (run : add a b cin before = .ok (out,after)) :
    BusEmission before after out (max a.width b.width) (fun values =>
      busWord (max a.width b.width) a values + busWord (max a.width b.width) b values +
      BitVec.ofNat (max a.width b.width) (boolNat (values cin))) := by
  have hp := add_correct a b cin hg ha hb hc run
  refine ⟨hp.good, hp.grows, hp.bounds, hp.width_eq, ?_⟩
  intro values hv
  have hz : values 0 = false := hv 0 (.const false) hp.good.zero
  simpa only [busWord_resize _ a values hz, busWord_resize _ b values hz] using hp.correct values hv

/-- Actual unsigned comparison compares the natural values of the original buses. -/
theorem less_unsigned_correct (a b : Bus) {before after : Builder} {out : Wire}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : less a b before = .ok (out,after)) :
    Emission before after out (fun values =>
      decide (bitsValue (a.bits.toList.map values) < bitsValue (b.bits.toList.map values))) := by
  have hp := less_bus_correct a b hg ha hb run
  refine ⟨hp.good, hp.grows, hp.bound, ?_⟩
  intro values hv
  have hz : values 0 = false := hv 0 (.const false) hp.good.zero
  simpa only [resize_bitsValue_of_le _ a values hz (Nat.le_max_left _ _),
    resize_bitsValue_of_le _ b values hz (Nat.le_max_right _ _)] using hp.correct values hv

/-- Actual vector selection chooses one original bus at the common result width. -/
theorem select_bus_correct (select : Wire) (a b : Bus) {before after : Builder} {out : Bus}
    (hg : Good before) (hs : select < before.circuit.nodes.size)
    (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : Backend.select select a b before = .ok (out,after)) :
    BusEmission before after out (max a.width b.width) (fun values =>
      if values select then busWord (max a.width b.width) a values
      else busWord (max a.width b.width) b values) := by
  have hp := BackendWordProofs.select_bus_correct select a b hg hs ha hb run
  refine ⟨hp.good, hp.grows, hp.bounds, hp.width_eq, ?_⟩
  intro values hv
  have hz : values 0 = false := hv 0 (.const false) hp.good.zero
  simpa only [busWord_resize _ a values hz, busWord_resize _ b values hz] using hp.correct values hv

/-- Original buses and the actual evaluator, before and after synthesis. -/
theorem add_evaluate_from_original (a b : Bus) (cin : Wire)
    {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList) (hc : cin < before.circuit.nodes.size)
    (run : add a b cin before = .ok (out,after)) (inputs states : Array Bool) :
    busWord (max a.width b.width) out (arrayValues (evaluate after.circuit inputs states)) =
      busWord (max a.width b.width) a (arrayValues (evaluate before.circuit inputs states)) +
      busWord (max a.width b.width) b (arrayValues (evaluate before.circuit inputs states)) +
      BitVec.ofNat (max a.width b.width)
        (boolNat (arrayValues (evaluate before.circuit inputs states) cin)) := by
  have hz : arrayValues (evaluate before.circuit inputs states) 0 = false :=
    (evaluate_realizes _ _ _ hg.topological) 0 (.const false) hg.zero
  simpa only [busWord_resize _ a _ hz, busWord_resize _ b _ hz] using
    BackendWordProofs.add_evaluate_from_original a b cin hg ha hb hc run inputs states

theorem less_evaluate_from_original (a b : Bus) {before after : Builder} {out : Wire}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : less a b before = .ok (out,after)) (inputs states : Array Bool) :
    arrayValues (evaluate after.circuit inputs states) out =
      decide (bitsValue (a.bits.toList.map (arrayValues (evaluate before.circuit inputs states))) <
        bitsValue (b.bits.toList.map (arrayValues (evaluate before.circuit inputs states)))) := by
  have hz : arrayValues (evaluate before.circuit inputs states) 0 = false :=
    (evaluate_realizes _ _ _ hg.topological) 0 (.const false) hg.zero
  simpa only [resize_bitsValue_of_le _ a _ hz (Nat.le_max_left _ _),
    resize_bitsValue_of_le _ b _ hz (Nat.le_max_right _ _)] using
    BackendWordProofs.less_evaluate_from_original a b hg ha hb run inputs states

theorem select_evaluate_from_original (select : Wire) (a b : Bus)
    {before after : Builder} {out : Bus}
    (hg : Good before) (hs : select < before.circuit.nodes.size)
    (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : Backend.select select a b before = .ok (out,after)) (inputs states : Array Bool) :
    busWord (max a.width b.width) out (arrayValues (evaluate after.circuit inputs states)) =
      if arrayValues (evaluate before.circuit inputs states) select then
        busWord (max a.width b.width) a (arrayValues (evaluate before.circuit inputs states))
      else busWord (max a.width b.width) b (arrayValues (evaluate before.circuit inputs states)) := by
  have hz : arrayValues (evaluate before.circuit inputs states) 0 = false :=
    (evaluate_realizes _ _ _ hg.topological) 0 (.const false) hg.zero
  simpa only [busWord_resize _ a _ hz, busWord_resize _ b _ hz] using
    BackendWordProofs.select_evaluate_from_original select a b hg hs ha hb run inputs states

/-- Word IR addition refinement with denotation premises on the original buses. -/
theorem add_refines_wordIR (a b : Bus)
    (x y : WordIR.Expr (max a.width b.width))
    (env : (w : Nat) → String → BitVec w) (refs : (w : Nat) → Nat → BitVec w)
    {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : add a b 0 before = .ok (out,after))
    (values : Wire → Bool) (hv : Realizes after.circuit.nodes values)
    (hx : busWord (max a.width b.width) a values = x.eval env refs)
    (hy : busWord (max a.width b.width) b values = y.eval env refs) :
    busWord (max a.width b.width) out values = (WordIR.Expr.binary .add x y).eval env refs := by
  have hz : 0 < before.circuit.nodes.size :=
    Nat.lt_of_lt_of_le (by decide : 0 < 2) hg.size_ge_two
  have h := add_bus_correct a b 0 hg ha hb hz run
  have hzero : values 0 = false := hv 0 (.const false) h.good.zero
  simpa [hx, hy, hzero, boolNat, WordIR.Expr.eval] using h.correct values hv

/-- Word IR unsigned comparison refinement without intermediate resize premises. -/
theorem less_refines_wordIR (a b : Bus)
    (x y : WordIR.Expr (max a.width b.width))
    (env : (w : Nat) → String → BitVec w) (refs : (w : Nat) → Nat → BitVec w)
    {before after : Builder} {out : Wire}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : less a b before = .ok (out,after))
    (values : Wire → Bool) (hv : Realizes after.circuit.nodes values)
    (hx : busWord (max a.width b.width) a values = x.eval env refs)
    (hy : busWord (max a.width b.width) b values = y.eval env refs) :
    BitVec.ofNat 1 (boolNat (values out)) = (WordIR.Expr.compare .lt false x y).eval env refs := by
  have h := less_unsigned_correct a b hg ha hb run
  rw [h.correct values hv]
  have hax := busWord_toNat_of_le (max a.width b.width) a values (Nat.le_max_left _ _)
  have hby := busWord_toNat_of_le (max a.width b.width) b values (Nat.le_max_right _ _)
  simp only [WordIR.Expr.eval, ← hx, ← hy, hax, hby, Bool.false_eq_true, if_false, boolNat]

/-- Word IR vector MUX refinement on the original data buses. -/
theorem select_refines_wordIR (select : Wire) (a b : Bus)
    (condition : WordIR.Expr 1) (x y : WordIR.Expr (max a.width b.width))
    (env : (w : Nat) → String → BitVec w) (refs : (w : Nat) → Nat → BitVec w)
    {before after : Builder} {out : Bus}
    (hg : Good before) (hs : select < before.circuit.nodes.size)
    (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : Backend.select select a b before = .ok (out,after))
    (values : Wire → Bool) (hv : Realizes after.circuit.nodes values)
    (hc : values select = ((condition.eval env refs).toNat != 0))
    (hx : busWord (max a.width b.width) a values = x.eval env refs)
    (hy : busWord (max a.width b.width) b values = y.eval env refs) :
    busWord (max a.width b.width) out values = (WordIR.Expr.mux condition x y).eval env refs := by
  have h := select_bus_correct select a b hg hs ha hb run
  simpa only [WordIR.Expr.eval, hc, hx, hy] using h.correct values hv

end LeanEDA.BackendBusProofs
