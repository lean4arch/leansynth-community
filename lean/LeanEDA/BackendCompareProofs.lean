import LeanEDA.BackendBitwiseProofs
import LeanEDA.LoweringSpec

/-! Correctness of the actual equality and signed/unsigned comparison pipelines. -/
namespace LeanEDA.BackendCompareProofs
open Backend Synth DagProofs BackendWordProofs BackendBusProofs BusStructuralProofs
open BackendBitwiseProofs LoweringProofs

theorem getD_bounded (bus : Bus) {limit : Nat}
    (hb : Bounded limit bus.bits.toList) (hz : 0 < limit) (i : Nat) :
    bus.bits[i]?.getD 0 < limit := by
  cases hi : bus.bits[i]? with
  | none => simpa [hi] using hz
  | some wire => exact hb wire (by simpa only [Array.mem_toList_iff] using Array.mem_of_getElem? hi)

theorem last_value (bus : Bus) (values : Wire → Bool) (hz : values 0 = false) :
    values (bus.bits[bus.width-1]?.getD 0) = (busWord bus.width bus values).msb := by
  rw [BitVec.msb_eq_getLsbD_last,busWord_own_getLsbD]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,Array.getElem?_toList]
  cases bus.bits[bus.width-1]? <;> simp [hz]

theorem last_value_at (width : Nat) (bus : Bus) (values : Wire → Bool)
    (hw : width = bus.width) (hz : values 0 = false) :
    values (bus.bits[bus.width-1]?.getD 0) = (busWord width bus values).msb := by
  subst width
  exact last_value bus values hz

theorem equal_correct_at (width : Nat) (a b : Bus)
    (hw : width = max a.width b.width) {before after : Builder} {out : Wire}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : equal a b before = .ok (out,after)) :
    Emission before after out (fun values => decide (busWord width a values = busWord width b values)) := by
  subst width
  exact equal_correct a b hg ha hb run

theorem signed_less_formula (a b : BitVec width) :
    (if a.msb ^^ b.msb then a.msb else decide (a.toNat < b.toNat)) =
      decide (a.toInt < b.toInt) := by
  cases ha : a.msb <;> cases hb : b.msb
  · simp [ha,hb,BitVec.toInt_eq_msb_cond]
  · have hap := BitVec.toInt_nonneg_of_msb_false ha
    have hbn := BitVec.toInt_neg_of_msb_true hb
    simp only [ha,hb,Bool.false_xor,Bool.false_eq_true,if_true]
    have h : ¬a.toInt < b.toInt := by omega
    simp [h]
  · have han := BitVec.toInt_neg_of_msb_true ha
    have hbp := BitVec.toInt_nonneg_of_msb_false hb
    simp only [ha,hb,Bool.xor_false,if_true]
    have h : a.toInt < b.toInt := by omega
    simp [h]
  · simp [ha,hb,BitVec.toInt_eq_msb_cond]

def signedLess (a b : Bus) : Build Wire := do
  let lt ← less a b
  let x := a.bits[a.width-1]?.getD 0
  let y := b.bits[b.width-1]?.getD 0
  mux (← xor2 x y) x lt

theorem signedLess_run (a b : Bus) (before : Builder) :
    signedLess a b before =
      match less a b before with
      | .error e => Except.error e
      | .ok (lt,mid) =>
        match xor2 (a.bits[a.width-1]?.getD 0) (b.bits[b.width-1]?.getD 0) mid with
        | .error e => Except.error e
        | .ok (different,last) => mux different (a.bits[a.width-1]?.getD 0) lt last := by
  simp only [signedLess,Bind.bind,StateT.bind,Functor.map,StateT.map,Pure.pure,StateT.pure]
  cases less a b before with
  | error e => rfl
  | ok p =>
    rcases p with ⟨lt,mid⟩
    simp only [Except.bind,Except.pure]
    cases xor2 (a.bits[a.width-1]?.getD 0) (b.bits[b.width-1]?.getD 0) mid with
    | error e => rfl
    | ok p => cases p; rfl

theorem signedLess_correct (width : Nat) (a b : Bus)
    {before after : Builder} {out : Wire} (hg : Good before)
    (haw : a.width = width) (hbw : b.width = width)
    (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : signedLess a b before = .ok (out,after)) :
    Emission before after out (fun values =>
      decide ((busWord width a values).toInt < (busWord width b values).toInt)) := by
  have hz := Nat.lt_of_lt_of_le (by decide : 0 < 2) hg.size_ge_two
  have hax := getD_bounded a ha hz (a.width-1)
  have hby := getD_bounded b hb hz (b.width-1)
  rw [signedLess_run] at run
  cases hl : less a b before with
  | error e => simp only [hl] at run; contradiction
  | ok p =>
    rcases p with ⟨lt,mid⟩
    simp only [hl] at run
    have hlp := less_unsigned_correct a b hg ha hb hl
    cases hd : xor2 (a.bits[a.width-1]?.getD 0) (b.bits[b.width-1]?.getD 0) mid with
    | error e => simp only [hd] at run; contradiction
    | ok p =>
      rcases p with ⟨different,last⟩
      simp only [hd] at run
      have hdp := xor2_correct hlp.good (Nat.lt_of_lt_of_le hax hlp.grows.size_le)
        (Nat.lt_of_lt_of_le hby hlp.grows.size_le) hd
      have hmp := mux_correct hdp.good hdp.bound
        (Nat.lt_of_lt_of_le hax (hlp.grows.trans hdp.grows).size_le)
        (Nat.lt_of_lt_of_le hlp.bound hdp.grows.size_le) run
      refine ⟨hmp.good,hlp.grows.trans (hdp.grows.trans hmp.grows),hmp.bound,?_⟩
      intro values hv
      have hzv : values 0 = false := hv 0 (.const false) hmp.good.zero
      rw [hmp.correct values hv,hdp.correct values (Realizes.prefix hmp.grows hv),
        hlp.correct values (Realizes.prefix (hdp.grows.trans hmp.grows) hv)]
      have hav : values (a.bits[a.width-1]?.getD 0) = (busWord width a values).msb := by
        exact last_value_at width a values haw.symm hzv
      have hbv : values (b.bits[b.width-1]?.getD 0) = (busWord width b values).msb := by
        exact last_value_at width b values hbw.symm hzv
      rw [hav,hbv,← busWord_toNat_of_le width a values (Nat.le_of_eq haw),
        ← busWord_toNat_of_le width b values (Nat.le_of_eq hbw)]
      exact signed_less_formula _ _

def compareWire (op : WordIR.Compare) (signed : Bool) (a b : Bus) : Build Wire :=
  match op with
  | .eq => equal a b
  | .lt => if signed then signedLess a b else less a b

theorem compileCompare_run (op : WordIR.Compare) (signed : Bool) (a b : Bus) (before : Builder) :
    compileCompare op signed a b before =
      match compareWire op signed a b before with
      | .error e => Except.error e
      | .ok (wire,after) => Except.ok (Bus.ofArray #[wire],after) := by
  have he : compileCompare op signed a b = (do
      let wire ← compareWire op signed a b
      pure (Bus.ofArray #[wire])) := by
    have heq : (WordIR.Compare.eq == WordIR.Compare.eq) = true := rfl
    have hlt : (WordIR.Compare.lt == WordIR.Compare.eq) = false := rfl
    cases op <;> cases signed <;> simp [compileCompare,compareWire,signedLess,heq,hlt,bind_assoc]
  rw [he]
  simp only [run_bind,run_pure]
  cases compareWire op signed a b before with
  | error e => rfl
  | ok p => cases p; rfl

theorem compileCompare_correct (op : WordIR.Compare) (signed : Bool)
    (width : Nat) (a b : Bus) {before after : Builder} {out : Bus}
    (hg : Good before) (haw : a.width = width) (hbw : b.width = width)
    (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : compileCompare op signed a b before = .ok (out,after)) :
    BusEmission before after out 1 (fun values =>
      compareValue op signed (busWord width a values) (busWord width b values)) := by
  rw [compileCompare_run] at run
  cases hr : compareWire op signed a b before with
  | error e => simp only [hr] at run; contradiction
  | ok p =>
    rcases p with ⟨wire,finish⟩
    simp only [hr] at run
    cases run
    cases op with
    | eq =>
      have h := equal_correct_at width a b (by simp [haw,hbw]) hg ha hb hr
      refine ⟨h.good,h.grows,singleton_bounded wire h.bound,rfl,?_⟩
      intro values hv
      rw [singleton_value,h.correct values hv]
      simp [haw,hbw,compareValue,WordIR.Expr.eval,boolNat,beq_iff_eq]
    | lt =>
      cases signed with
      | false =>
        have h := less_unsigned_correct a b hg ha hb hr
        refine ⟨h.good,h.grows,singleton_bounded wire h.bound,rfl,?_⟩
        intro values hv
        rw [singleton_value,h.correct values hv,
          ← busWord_toNat_of_le width a values (Nat.le_of_eq haw),
          ← busWord_toNat_of_le width b values (Nat.le_of_eq hbw)]
        rfl
      | true =>
        have h := signedLess_correct width a b hg haw hbw ha hb hr
        refine ⟨h.good,h.grows,singleton_bounded wire h.bound,rfl,?_⟩
        intro values hv
        rw [singleton_value,h.correct values hv]
        rfl

end LeanEDA.BackendCompareProofs
