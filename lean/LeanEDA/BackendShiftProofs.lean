import LeanEDA.BackendBitwiseProofs
import LeanEDA.LoweringSpec
import Init.Data.Range.Lemmas

/-! Correctness of the actual staged barrel shifter and its production loop. -/
namespace LeanEDA.BackendShiftProofs

open Backend Synth DagProofs BackendWordProofs BackendBusProofs
open BackendBitwiseProofs BusStructuralProofs LoweringProofs

def logicalShift (left : Bool) (value : BitVec width) (amount : Nat) : BitVec width :=
  if left then value <<< amount else value >>> amount

def shiftMove (width amount : Nat) (left : Bool) (bus : Bus) : Bus :=
  Bus.ofArray ((Array.range width).map fun i =>
    if left then if i < amount then 0 else bus.bits[i - amount]?.getD 0
    else bus.bits[i + amount]?.getD 0)

def shiftStep (width : Nat) (amount : Bus) (left : Bool) (bus : Bus) (index : Nat) : Build Bus :=
  select amount.bits[index]! (shiftMove width (2^index) left bus) bus

@[simp] theorem shiftMove_width (width amount : Nat) (left : Bool) (bus : Bus) :
    (shiftMove width amount left bus).width = width := by simp [shiftMove]

theorem wire_getD_bounded (bus : Bus) (i : Nat) {limit : Nat}
    (hb : Bounded limit bus.bits.toList) (hz : 0 < limit) : bus.bits[i]?.getD 0 < limit := by
  cases hi : bus.bits[i]? with
  | none => simpa [hi] using hz
  | some wire =>
    have hm : wire ∈ bus.bits.toList := by simpa using Array.mem_of_getElem? hi
    simpa [hi] using hb wire hm

theorem wire_getD_value (bus : Bus) (values : Wire → Bool) (hz : values 0 = false) (i : Nat) :
    values (bus.bits[i]?.getD 0) = (busWord bus.width bus values).getLsbD i := by
  rw [busWord_own_getLsbD]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList]
  cases hi : bus.bits[i]? <;> simp [hi, hz]

theorem shiftMove_bounded (width amount : Nat) (left : Bool) (bus : Bus) {limit : Nat}
    (hb : Bounded limit bus.bits.toList) (hz : 0 < limit) :
    Bounded limit (shiftMove width amount left bus).bits.toList := by
  intro wire hw
  simp only [shiftMove, bits_ofArray, Array.toList_map, List.mem_map] at hw
  obtain ⟨i, _, rfl⟩ := hw
  cases left with
  | false => exact wire_getD_bounded bus (i + amount) hb hz
  | true =>
    by_cases hi : i < amount
    · simpa [hi] using hz
    · simpa [hi] using wire_getD_bounded bus (i - amount) hb hz

theorem shiftMove_value (width amount : Nat) (left : Bool) (bus : Bus)
    (hw : bus.width = width) (values : Wire → Bool) (hz : values 0 = false) :
    busWord width (shiftMove width amount left bus) values =
      logicalShift left (busWord width bus values) amount := by
  subst width
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [busWord_getLsbD]
  simp only [hi, decide_true, Bool.true_and, shiftMove, bits_ofArray,
    List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
    Array.getElem?_map, Array.getElem?_range, if_pos hi, Option.map_some, Option.getD_some]
  cases left with
  | false => simpa [logicalShift, Nat.add_comm] using wire_getD_value bus values hz (i + amount)
  | true =>
    by_cases hm : i < amount
    · simp [logicalShift, hm, hi, hz]
    · simpa [logicalShift, hm, hi] using wire_getD_value bus values hz (i - amount)

/-- This is an equality with the production imperative loop, not a replacement
    implementation assumed to have the same behavior. -/
theorem shift_eq_foldlM (a b : Bus) (left : Bool) :
    shift a b left = (List.range b.width).foldlM (shiftStep a.width b left) a := by
  simp [shift, shiftStep, shiftMove, Std.Range.forIn_eq_forIn_range',
    List.forIn_yield_eq_foldlM, Std.Range.size, List.range_eq_range']
  rfl

theorem shiftStep_correct (width : Nat) (a b : Bus) (left : Bool) (index : Nat)
    {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList) (hw : a.width = width)
    (hi : index < b.width)
    (run : shiftStep width b left a index before = .ok (out, after)) :
    BusEmission before after out width (fun values =>
      if values b.bits[index]! then logicalShift left (busWord width a values) (2^index)
      else busWord width a values) := by
  have hz : 0 < before.circuit.nodes.size := by have := hg.size_ge_two; omega
  have hs := bounded_getElem! b hb hi
  have hm := shiftMove_bounded width (2^index) left a ha hz
  have hp := BackendBusProofs.select_bus_correct b.bits[index]!
    (shiftMove width (2^index) left a) a hg hs hm ha run
  have hwidth : max (shiftMove width (2^index) left a).width a.width = width := by simp [hw]
  rw [hwidth] at hp
  refine ⟨hp.good, hp.grows, hp.bounds, hp.width_eq, ?_⟩
  intro values hv
  have hzero : values 0 = false := hv 0 (.const false) hp.good.zero
  simpa only [shiftMove_value width (2^index) left a hw values hzero] using hp.correct values hv

theorem bus_foldlM_cons_run (f : Bus → Nat → Build Bus) (bus : Bus) (index : Nat)
    (indices : List Nat) (before : Builder) :
    ((index :: indices).foldlM f bus) before =
      match f bus index before with
      | .error error => .error error
      | .ok (next, mid) => (indices.foldlM f next) mid := by
  rw [List.foldlM_cons, run_bind]
  cases f bus index before with
  | error error => rfl
  | ok result => cases result; rfl

theorem shift_fold_correct (width : Nat) (a b : Bus) (left : Bool) (indices : List Nat)
    {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList) (hw : a.width = width)
    (hi : ∀ index ∈ indices, index < b.width)
    (run : (indices.foldlM (shiftStep width b left) a) before = .ok (out, after)) :
    BusEmission before after out width (fun values =>
      indices.foldl (fun value index =>
        if values b.bits[index]! then logicalShift left value (2^index) else value)
        (busWord width a values)) := by
  induction indices generalizing a before with
  | nil =>
    change Except.ok (a, before) = .ok (out, after) at run
    cases run
    exact ⟨hg, Prefix.refl _, ha, hw, fun _ _ => rfl⟩
  | cons index indices ih =>
    rw [bus_foldlM_cons_run] at run
    cases hr : shiftStep width b left a index before with
    | error error => simp [hr] at run
    | ok result =>
      rcases result with ⟨next, mid⟩
      have cell := shiftStep_correct width a b left index hg ha hb hw (hi index (by simp)) hr
      have tail := ih next cell.good cell.bounds (Bounded.mono cell.grows.size_le hb) cell.width_eq
        (fun i hm => hi i (List.mem_cons_of_mem index hm)) (by simpa only [hr] using run)
      refine ⟨tail.good, cell.grows.trans tail.grows, tail.bounds, tail.width_eq, ?_⟩
      intro values hv
      rw [tail.correct values hv, cell.correct values (Realizes.prefix tail.grows hv)]
      rfl

@[simp] theorem logicalShift_zero (left : Bool) (value : BitVec width) :
    logicalShift left value 0 = value := by cases left <;> simp [logicalShift]

theorem logicalShift_add (left : Bool) (value : BitVec width) (a b : Nat) :
    logicalShift left value (a + b) = logicalShift left (logicalShift left value a) b := by
  cases left
  · exact BitVec.shiftRight_add value a b
  · exact BitVec.shiftLeft_add value a b

theorem partialAmount_succ (value : BitVec width) (index : Nat) :
    value.toNat % 2^(index + 1) = value.toNat % 2^index +
      (if value.getLsbD index then 2^index else 0) := by
  rw [Nat.mod_pow_succ]
  change _ = _ + (if value.toNat.testBit index then _ else _)
  rw [Nat.testBit_to_div_mod]
  have hb := Nat.mod_lt (value.toNat / 2^index) (by decide : 0 < 2)
  by_cases h : value.toNat / 2^index % 2 = 1
  · simp [h]
  · have hz : value.toNat / 2^index % 2 = 0 := by omega
    simp [hz]

theorem logicalShift_fold (left : Bool) (a : BitVec width) (b : BitVec amountWidth) (count : Nat) :
    (List.range count).foldl (fun value index =>
      if b.getLsbD index then logicalShift left value (2^index) else value) a =
      logicalShift left a (b.toNat % 2^count) := by
  induction count with
  | zero => simp [Nat.mod_one]
  | succ count ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, ih, partialAmount_succ]
    cases h : b.getLsbD count <;> simp [h, logicalShift_add]

theorem foldl_congr_on {α β : Type} (items : List α) (initial : β)
    (f g : β → α → β) (h : ∀ acc item, item ∈ items → f acc item = g acc item) :
    items.foldl f initial = items.foldl g initial := by
  induction items generalizing initial with
  | nil => rfl
  | cons item items ih =>
    simp only [List.foldl_cons]
    rw [h initial item (by simp)]
    apply ih
    intro acc x hx
    exact h acc x (List.mem_cons_of_mem item hx)

/-- Arbitrary-width logical shifts, including amounts at or beyond the word width. -/
theorem shift_correct (a b : Bus) (left : Bool) {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : shift a b left before = .ok (out, after)) :
    BusEmission before after out a.width (fun values =>
      logicalShift left (busWord a.width a values) (busWord b.width b values).toNat) := by
  rw [shift_eq_foldlM] at run
  have hp := shift_fold_correct a.width a b left (List.range b.width) hg ha hb rfl
    (fun _ hi => List.mem_range.mp hi) run
  refine ⟨hp.good, hp.grows, hp.bounds, hp.width_eq, ?_⟩
  intro values hv
  rw [hp.correct values hv]
  have he : (List.range b.width).foldl (fun value index =>
      if values b.bits[index]! then logicalShift left value (2^index) else value)
      (busWord a.width a values) =
      (List.range b.width).foldl (fun value index =>
        if (busWord b.width b values).getLsbD index then logicalShift left value (2^index) else value)
        (busWord a.width a values) := by
    apply foldl_congr_on
    intro acc index hi
    rw [busWord_bit b.width b values rfl index (List.mem_range.mp hi)]
  rw [he, logicalShift_fold, Nat.mod_eq_of_lt (busWord b.width b values).isLt]

theorem compileShift_logical_correct (left arithmetic : Bool)
    (hlogical : left = true ∨ arithmetic = false) (width amountWidth : Nat) (a b : Bus)
    {before after : Builder} {out : Bus}
    (hg : Good before) (haw : a.width = width) (hbw : b.width = amountWidth)
    (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : compileShift left arithmetic a b before = .ok (out, after)) :
    BusEmission before after out width (fun values =>
      shiftValue left arithmetic (busWord width a values) (busWord amountWidth b values)) := by
  have hfalse : (!left && arithmetic) = false := by
    rcases hlogical with h | h <;> simp [h]
  simp only [compileShift, hfalse, Bool.false_eq_true, if_false] at run
  have hp := shift_correct a b left hg ha hb run
  cases haw
  cases hbw
  convert hp using 1
  funext values
  rcases hlogical with h | h <;> simp [shiftValue, WordIR.Expr.eval, logicalShift, h]

def arithmeticMove (width amount : Nat) (bus : Bus) : Bus :=
  let fill := bus.bits[width - 1]?.getD 0
  Bus.ofArray ((Array.range width).map fun i => bus.bits[i + amount]?.getD fill)

def arithmeticStep (width : Nat) (amount : Bus) (bus : Bus) (index : Nat) : Build Bus :=
  select amount.bits[index]! (arithmeticMove width (2^index) bus) bus

@[simp] theorem arithmeticMove_width (width amount : Nat) (bus : Bus) :
    (arithmeticMove width amount bus).width = width := by simp [arithmeticMove]

theorem wire_getD_bounded_fill (bus : Bus) (i fill : Nat) {limit : Nat}
    (hb : Bounded limit bus.bits.toList) (hf : fill < limit) :
    bus.bits[i]?.getD fill < limit := by
  cases hi : bus.bits[i]? with
  | none => simpa [hi] using hf
  | some wire =>
    have hm : wire ∈ bus.bits.toList := by simpa using Array.mem_of_getElem? hi
    simpa [hi] using hb wire hm

theorem wire_getD_value_fill (bus : Bus) (values : Wire → Bool) (fill i : Nat) :
    values (bus.bits[i]?.getD fill) =
      if i < bus.width then (busWord bus.width bus values).getLsbD i else values fill := by
  by_cases hi : i < bus.width
  · have hi' : i < bus.bits.size := by simpa [Bus.bits] using hi
    rw [if_pos hi, busWord_bit bus.width bus values rfl i hi]
    simp only [Array.getElem?_eq_getElem hi', Option.getD_some, getElem!_pos bus.bits i hi']
  · have hi' : bus.bits.size ≤ i := by simpa [Bus.bits] using Nat.le_of_not_lt hi
    simp [hi, Array.getElem?_eq_none hi']

theorem arithmeticMove_bounded (width amount : Nat) (bus : Bus) {limit : Nat}
    (hb : Bounded limit bus.bits.toList) (hz : 0 < limit) :
    Bounded limit (arithmeticMove width amount bus).bits.toList := by
  intro wire hw
  simp only [arithmeticMove, bits_ofArray, Array.toList_map, List.mem_map] at hw
  obtain ⟨i, _, rfl⟩ := hw
  exact wire_getD_bounded_fill bus (i + amount) _ hb (wire_getD_bounded bus (width - 1) hb hz)

theorem arithmeticMove_value (width amount : Nat) (bus : Bus) (hw : bus.width = width)
    (values : Wire → Bool) (hz : values 0 = false) :
    busWord width (arithmeticMove width amount bus) values =
      (busWord width bus values).sshiftRight amount := by
  subst width
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [busWord_getLsbD]
  simp only [hi, decide_true, Bool.true_and, arithmeticMove, bits_ofArray,
    List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
    Array.getElem?_map, Array.getElem?_range, if_pos hi, ite_true, Option.map_some, Option.getD_some]
  change values (bus.bits[i + amount]?.getD (bus.bits[bus.width - 1]?.getD 0)) =
    ((busWord bus.width bus values).sshiftRight amount).getLsbD i
  rw [wire_getD_value_fill bus values (bus.bits[bus.width - 1]?.getD 0) (i + amount),
    wire_getD_value bus values hz,
    ← BitVec.msb_eq_getLsbD_last]
  simp [BitVec.getLsbD_sshiftRight, Nat.not_le.mpr hi, Nat.add_comm]

theorem arithmeticShift_eq_foldlM (a b : Bus) :
    arithmeticShift a b = (List.range b.width).foldlM (arithmeticStep a.width b) a := by
  simp [arithmeticShift, arithmeticStep, arithmeticMove, Std.Range.forIn_eq_forIn_range',
    List.forIn_yield_eq_foldlM, Std.Range.size, List.range_eq_range']
  rfl

theorem arithmeticStep_correct (width : Nat) (a b : Bus) (index : Nat)
    {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList) (hw : a.width = width)
    (hi : index < b.width)
    (run : arithmeticStep width b a index before = .ok (out, after)) :
    BusEmission before after out width (fun values =>
      if values b.bits[index]! then (busWord width a values).sshiftRight (2^index)
      else busWord width a values) := by
  have hz : 0 < before.circuit.nodes.size := by have := hg.size_ge_two; omega
  have hs := bounded_getElem! b hb hi
  have hm := arithmeticMove_bounded width (2^index) a ha hz
  have hp := BackendBusProofs.select_bus_correct b.bits[index]!
    (arithmeticMove width (2^index) a) a hg hs hm ha run
  have hwidth : max (arithmeticMove width (2^index) a).width a.width = width := by simp [hw]
  rw [hwidth] at hp
  refine ⟨hp.good, hp.grows, hp.bounds, hp.width_eq, ?_⟩
  intro values hv
  have hzero : values 0 = false := hv 0 (.const false) hp.good.zero
  simpa only [arithmeticMove_value width (2^index) a hw values hzero] using hp.correct values hv

theorem arithmetic_fold_correct (width : Nat) (a b : Bus) (indices : List Nat)
    {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList) (hw : a.width = width)
    (hi : ∀ index ∈ indices, index < b.width)
    (run : (indices.foldlM (arithmeticStep width b) a) before = .ok (out, after)) :
    BusEmission before after out width (fun values =>
      indices.foldl (fun value index =>
        if values b.bits[index]! then value.sshiftRight (2^index) else value)
        (busWord width a values)) := by
  induction indices generalizing a before with
  | nil =>
    change Except.ok (a, before) = .ok (out, after) at run
    cases run
    exact ⟨hg, Prefix.refl _, ha, hw, fun _ _ => rfl⟩
  | cons index indices ih =>
    rw [bus_foldlM_cons_run] at run
    cases hr : arithmeticStep width b a index before with
    | error error => simp [hr] at run
    | ok result =>
      rcases result with ⟨next, mid⟩
      have cell := arithmeticStep_correct width a b index hg ha hb hw (hi index (by simp)) hr
      have tail := ih next cell.good cell.bounds (Bounded.mono cell.grows.size_le hb) cell.width_eq
        (fun i hm => hi i (List.mem_cons_of_mem index hm)) (by simpa only [hr] using run)
      refine ⟨tail.good, cell.grows.trans tail.grows, tail.bounds, tail.width_eq, ?_⟩
      intro values hv
      rw [tail.correct values hv, cell.correct values (Realizes.prefix tail.grows hv)]
      rfl

theorem arithmeticShift_fold (a : BitVec width) (b : BitVec amountWidth) (count : Nat) :
    (List.range count).foldl (fun value index =>
      if b.getLsbD index then value.sshiftRight (2^index) else value) a =
      a.sshiftRight (b.toNat % 2^count) := by
  induction count with
  | zero => simp [Nat.mod_one]
  | succ count ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, ih, partialAmount_succ]
    cases h : b.getLsbD count <;> simp [h, BitVec.sshiftRight_add]

/-- The production arithmetic barrel shifter, with sign replication at every stage. -/
theorem arithmeticShift_correct (a b : Bus) {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : arithmeticShift a b before = .ok (out, after)) :
    BusEmission before after out a.width (fun values =>
      (busWord a.width a values).sshiftRight (busWord b.width b values).toNat) := by
  rw [arithmeticShift_eq_foldlM] at run
  have hp := arithmetic_fold_correct a.width a b (List.range b.width) hg ha hb rfl
    (fun _ hi => List.mem_range.mp hi) run
  refine ⟨hp.good, hp.grows, hp.bounds, hp.width_eq, ?_⟩
  intro values hv
  rw [hp.correct values hv]
  have he : (List.range b.width).foldl (fun value index =>
      if values b.bits[index]! then value.sshiftRight (2^index) else value)
      (busWord a.width a values) =
      (List.range b.width).foldl (fun value index =>
        if (busWord b.width b values).getLsbD index then value.sshiftRight (2^index) else value)
        (busWord a.width a values) := by
    apply foldl_congr_on
    intro acc index hi
    rw [busWord_bit b.width b values rfl index (List.mem_range.mp hi)]
  rw [he, arithmeticShift_fold, Nat.mod_eq_of_lt (busWord b.width b values).isLt]

theorem arithmeticShift_saturated (value : BitVec width) (amount : Nat) (h : width ≤ amount) :
    value.sshiftRight amount = BitVec.ofInt width (if value.toInt < 0 then -1 else 0) := by
  cases hm : value.msb with
  | false =>
    have hnonneg := BitVec.toInt_nonneg_of_msb_false hm
    rw [BitVec.sshiftRight_eq_of_msb_false hm, BitVec.ushiftRight_eq_zero h]
    simp [Int.not_lt.mpr hnonneg]
  | true =>
    have hneg := BitVec.toInt_neg_of_msb_true hm
    rw [BitVec.sshiftRight_eq_of_msb_true hm, BitVec.ushiftRight_eq_zero h]
    simp only [hneg, if_true]
    change ~~~(0 : BitVec width) = BitVec.ofInt width (Int.negSucc 0)
    rw [BitVec.ofInt_negSucc_eq_not_ofNat]
    rfl

theorem arithmeticShift_eq_shiftValue (a : BitVec width) (b : BitVec amountWidth) :
    a.sshiftRight b.toNat = shiftValue false true a b := by
  simp only [shiftValue, WordIR.Expr.eval, WordIR.Expr.bitWidth, Bool.false_eq_true, if_false, if_true]
  by_cases h : width ≤ b.toNat
  · simp only [h, if_true]
    exact arithmeticShift_saturated a b.toNat h
  · simp only [h, if_false]
    rw [BitVec.sshiftRight_eq, Int.shiftRight_eq_div_pow]
    simp

/-- Complete production shift dispatch: logical left/right and arithmetic right. -/
theorem compileShift_correct (left arithmetic : Bool) (width amountWidth : Nat) (a b : Bus)
    {before after : Builder} {out : Bus}
    (hg : Good before) (haw : a.width = width) (hbw : b.width = amountWidth)
    (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : compileShift left arithmetic a b before = .ok (out, after)) :
    BusEmission before after out width (fun values =>
      shiftValue left arithmetic (busWord width a values) (busWord amountWidth b values)) := by
  by_cases h : left = true ∨ arithmetic = false
  · exact compileShift_logical_correct left arithmetic h width amountWidth a b hg haw hbw ha hb run
  · have hl : left = false := by cases left <;> simp_all
    have hs : arithmetic = true := by cases arithmetic <;> simp_all
    subst left
    subst arithmetic
    simp only [compileShift, Bool.not_false, Bool.true_and, if_true] at run
    have hp := arithmeticShift_correct a b hg ha hb run
    cases haw
    cases hbw
    simpa only [arithmeticShift_eq_shiftValue] using hp

end LeanEDA.BackendShiftProofs
