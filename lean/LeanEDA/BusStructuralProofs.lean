import LeanEDA.BackendBusProofs
import LeanEDA.Synth
import Init.Data.Array.Extract

/-!
# Correctness of actual structural bus operations

The results concern the executable literal builder, resize implementation and
array wiring expressions used by `Synth.lowerWord`. All widths are arbitrary
natural numbers, including zero; extraction beyond the source is zero-filled.
-/
namespace LeanEDA.BusStructuralProofs
open Backend DagProofs BackendWordProofs BackendBusProofs

@[simp] theorem literal_width (width value : Nat) :
    (literal width value).width = width := by
  simp [literal]

theorem literal_bounded (width value : Nat) {limit : Nat} (hsize : 2 ≤ limit) :
    Bounded limit (literal width value).bits.toList := by
  intro wire hw
  simp only [literal,bits_ofArray,Array.toList_map,List.mem_map] at hw
  obtain ⟨i,_,rfl⟩ := hw
  by_cases hbit : (BitVec.ofNat width value).getLsbD i = true
  · simpa [hbit] using (Nat.lt_of_lt_of_le (by decide : 1 < 2) hsize)
  · simpa [hbit] using (Nat.lt_of_lt_of_le (by decide : 0 < 2) hsize)

theorem literal_value (width value : Nat) (values : Wire → Bool)
    (hzero : values 0 = false) (hone : values 1 = true) :
    busWord width (literal width value) values = BitVec.ofNat width value := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [busWord_getLsbD,hi,decide_true,Bool.true_and,literal,bits_ofArray,
    List.getD_eq_getElem?_getD,List.getElem?_map,Array.getElem?_toList,
    Array.getElem?_map,Array.getElem?_range,if_pos hi,Option.map_some,Option.getD_some]
  cases hbit : (BitVec.ofNat width value).getLsbD i <;> simp [hbit,hzero,hone]

/-- The actual unsigned resize has precisely the Word IR's `ofInt` semantics. -/
theorem resize_unsigned_value (width : Nat) (bus : Bus) (values : Wire → Bool)
    (hzero : values 0 = false) :
    busWord width (resize bus width) values =
      BitVec.ofInt width (Int.ofNat (busWord bus.width bus values).toNat) := by
  simp only [Int.ofNat_eq_coe]
  rw [busWord_resize width bus values hzero,BitVec.ofInt_natCast,
    busWord_toNat_of_le bus.width bus values (Nat.le_refl _)]
  rfl

/-- No width mask is needed when reading a bus at its actual declared width. -/
theorem busWord_own_getLsbD (bus : Bus) (values : Wire → Bool) (i : Nat) :
    (busWord bus.width bus values).getLsbD i = (bus.bits.toList.map values).getD i false := by
  rw [← BitVec.testBit_toNat,busWord_toNat_of_le bus.width bus values (Nat.le_refl _),
    bitsValue_testBit]

theorem bitsValue_append (low high : List Bool) :
    bitsValue (low ++ high) = bitsValue low + 2^low.length * bitsValue high := by
  induction low with
  | nil => simp [bitsValue]
  | cons bit low ih =>
    simp only [List.cons_append,bitsValue,ih,List.length_cons,Nat.pow_succ]
    simp [Nat.mul_add,Nat.add_assoc,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

@[simp] theorem concat_width (hi lo : Bus) :
    (Bus.ofArray (lo.bits ++ hi.bits)).width = hi.width + lo.width := by
  simp [Bus.bits,Nat.add_comm]

theorem concat_bounded (hi lo : Bus) {limit : Nat}
    (hhi : Bounded limit hi.bits.toList) (hlo : Bounded limit lo.bits.toList) :
    Bounded limit (Bus.ofArray (lo.bits ++ hi.bits)).bits.toList := by
  intro wire hw
  simp only [bits_ofArray,Array.toList_append,List.mem_append] at hw
  rcases hw with hw | hw
  · exact hlo wire hw
  · exact hhi wire hw

/-- Concatenation is literal array wiring, with the low operand first. -/
theorem concat_value (hi lo : Bus) (values : Wire → Bool) :
    busWord (hi.width + lo.width) (Bus.ofArray (lo.bits ++ hi.bits)) values =
      BitVec.ofNat (hi.width + lo.width)
        ((busWord hi.width hi values).toNat * 2^lo.width +
          (busWord lo.width lo values).toNat) := by
  rw [busWord_toNat_of_le hi.width hi values (Nat.le_refl _),
    busWord_toNat_of_le lo.width lo values (Nat.le_refl _)]
  simp only [busWord,bits_ofArray,Array.toList_append,List.map_append,bitsValue_append,
    List.length_map,bits_length]
  simp [Nat.add_comm,Nat.mul_comm]

/-- The temporary array slice only contains wires from its source bus. -/
theorem extract_segment_bounded (offset width : Nat) (bus : Bus) {limit : Nat}
    (hb : Bounded limit bus.bits.toList) :
    Bounded limit (Bus.ofArray (bus.bits.extract offset (offset+width))).bits.toList := by
  intro wire hw
  have hm : wire ∈ bus.bits.extract offset (offset+width) := by
    simpa only [bits_ofArray,Array.mem_toList_iff] using hw
  obtain ⟨i,hi,hval⟩ := Array.mem_extract_iff_getElem.mp hm
  have hi' : offset+i < bus.bits.size := by omega
  have he : bus.bits[offset+i]? = some wire := by
    rw [Array.getElem?_eq_getElem hi',hval]
  exact hb wire (by simpa using Array.mem_of_getElem? he)

@[simp] theorem extract_width (offset width : Nat) (bus : Bus) :
    (resize (Bus.ofArray (bus.bits.extract offset (offset+width))) width).width = width := by simp

theorem extract_bounded (offset width : Nat) (bus : Bus) {limit : Nat}
    (hb : Bounded limit bus.bits.toList) (hzero : 0 < limit) :
    Bounded limit (resize (Bus.ofArray (bus.bits.extract offset (offset+width))) width).bits.toList :=
  resize_bounded _ _ (extract_segment_bounded offset width bus hb) hzero

/-- Reading a slice position agrees with reading its offset in the source,
    including source-out-of-range positions. -/
theorem extract_bit_value (offset width : Nat) (bus : Bus) (values : Wire → Bool)
    (i : Nat) (hi : i < width) :
    ((Bus.ofArray (bus.bits.extract offset (offset+width))).bits.toList.map values).getD i false =
      (bus.bits.toList.map values).getD (offset+i) false := by
  simp only [bits_ofArray,List.getD_eq_getElem?_getD,List.getElem?_map,
    Array.getElem?_toList,Array.getElem?_extract]
  by_cases h : offset+i < bus.bits.size
  · rw [if_pos (by omega)]
  · rw [if_neg (by omega),Array.getElem?_eq_none (by omega)]

theorem extract_eq_extractLsb (offset width : Nat) (bus : Bus) (values : Wire → Bool)
    (hzero : values 0 = false) :
    busWord width (resize (Bus.ofArray (bus.bits.extract offset (offset+width))) width) values =
      (busWord bus.width bus values).extractLsb' offset width := by
  rw [busWord_resize _ _ values hzero]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_extractLsb',busWord_own_getLsbD,busWord_getLsbD]
  simp only [hi,decide_true,Bool.true_and]
  exact extract_bit_value offset width bus values i hi

/-- The exact array-extract/resize expression used by `lowerWord` agrees with
    the Word IR's unsigned shift-and-truncate semantics at every finite width. -/
theorem extract_value (offset width : Nat) (bus : Bus) (values : Wire → Bool)
    (hzero : values 0 = false) :
    busWord width (resize (Bus.ofArray (bus.bits.extract offset (offset+width))) width) values =
      BitVec.ofNat width ((busWord bus.width bus values).toNat / 2^offset) := by
  rw [extract_eq_extractLsb offset width bus values hzero]
  simp only [BitVec.extractLsb',Nat.shiftRight_eq_div_pow]

@[simp] theorem signedResize_width (width : Nat) (bus : Bus) (sign : Bool) :
    (Synth.signedResize bus width sign).width = width := by
  simp [Synth.signedResize]

@[simp] theorem signedResize_false (width : Nat) (bus : Bus) :
    Synth.signedResize bus width false = resize bus width := by
  simp [Synth.signedResize,resize]

/-- The fallback selected by signed extension is an existing source wire or
    the dedicated zero wire; the empty-width case uses zero explicitly. -/
theorem sign_fill_bounded (bus : Bus) {limit : Nat}
    (hb : Bounded limit bus.bits.toList) (hzero : 0 < limit) :
    (if bus.width > 0 then bus.bits[bus.width-1]! else 0) < limit := by
  by_cases hp : bus.width > 0
  · have hlast : bus.width-1 < bus.bits.size := by simpa [Bus.bits] using (Nat.sub_one_lt hp.ne')
    rw [if_pos hp,getElem!_pos bus.bits (bus.width-1) hlast]
    have hm : bus.bits[bus.width-1]? = some bus.bits[bus.width-1] :=
      Array.getElem?_eq_getElem hlast
    exact hb _ (by simpa only [Array.mem_toList_iff] using Array.mem_of_getElem? hm)
  · simpa only [if_neg hp] using hzero

theorem signedResize_bounded (width : Nat) (bus : Bus) (sign : Bool) {limit : Nat}
    (hb : Bounded limit bus.bits.toList) (hzero : 0 < limit) :
    Bounded limit (Synth.signedResize bus width sign).bits.toList := by
  have hfill : (if sign && bus.width > 0 then bus.bits[bus.width-1]! else 0) < limit := by
    cases sign with
    | false => simpa using hzero
    | true => simpa using sign_fill_bounded bus hb hzero
  intro wire hw
  simp only [Synth.signedResize,bits_ofArray,Array.toList_map,List.mem_map] at hw
  obtain ⟨i,_,rfl⟩ := hw
  cases hi : bus.bits[i]? with
  | none => simpa [hi] using hfill
  | some wire =>
    exact hb wire (by simpa only [Array.mem_toList_iff] using Array.mem_of_getElem? hi)

/-- The actual last-wire/fallback expression evaluates to the source sign bit. -/
theorem sign_fill_value (bus : Bus) (values : Wire → Bool) (hzero : values 0 = false) :
    values (if bus.width > 0 then bus.bits[bus.width-1]! else 0) =
      (busWord bus.width bus values).msb := by
  rw [BitVec.msb_eq_getLsbD_last,busWord_own_getLsbD]
  by_cases hp : bus.width > 0
  · have hlast : bus.width-1 < bus.bits.size := by simpa [Bus.bits] using (Nat.sub_one_lt hp.ne')
    simp only [if_pos hp,getElem!_pos bus.bits (bus.width-1) hlast,
      List.getD_eq_getElem?_getD,List.getElem?_map,Array.getElem?_toList,
      Array.getElem?_eq_getElem hlast,Option.map_some,Option.getD_some]
    rfl
  · have hw : bus.width = 0 := by omega
    have hnone : bus.bits[bus.width-1]? = none :=
      Array.getElem?_eq_none (by simp [Bus.bits,hw])
    simp only [if_neg hp,hzero,List.getD_eq_getElem?_getD,List.getElem?_map,
      Array.getElem?_toList,hnone,Option.map_none,Option.getD_none]
    rfl

/-- Signed resize preserves low bits and repeats the actual source sign wire. -/
theorem signedResize_true_value (width : Nat) (bus : Bus) (values : Wire → Bool)
    (hzero : values 0 = false) :
    busWord width (Synth.signedResize bus width true) values =
      (busWord bus.width bus values).signExtend width := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend,busWord_getLsbD]
  simp only [hi,decide_true,Bool.true_and,Synth.signedResize,bits_ofArray,
    List.getD_eq_getElem?_getD,List.getElem?_map,Array.getElem?_toList,
    Array.getElem?_map,Array.getElem?_range,if_pos hi,if_true,decide_eq_true_eq,Option.map_some,Option.getD_some]
  dsimp only [Option.map,Option.getD]
  by_cases hin : i < bus.width
  · have hindex : i < bus.bits.size := by simpa [Bus.bits] using hin
    rw [if_pos hin,busWord_own_getLsbD]
    simp only [List.getD_eq_getElem?_getD,List.getElem?_map,Array.getElem?_toList,
      Array.getElem?_eq_getElem hindex,Option.map_some,Option.getD_some]
    rfl
  · have hnone : bus.bits[i]? = none := Array.getElem?_eq_none (by simpa [Bus.bits] using (Nat.le_of_not_gt hin))
    rw [if_neg hin,hnone]
    simpa only [Bool.true_and,decide_eq_true_eq,Option.getD_none] using sign_fill_value bus values hzero

/-- Both branches match the actual typed Word IR resize definition, for every
    finite source/target width, including truncation and zero-width sources. -/
theorem signedResize_value (width : Nat) (bus : Bus) (sign : Bool) (values : Wire → Bool)
    (hzero : values 0 = false) :
    busWord width (Synth.signedResize bus width sign) values =
      BitVec.ofInt width (if sign then (busWord bus.width bus values).toInt
        else Int.ofNat (busWord bus.width bus values).toNat) := by
  cases sign with
  | false => simpa only [signedResize_false,Bool.false_eq_true,if_false] using
      resize_unsigned_value width bus values hzero
  | true => simpa [BitVec.signExtend] using
      signedResize_true_value width bus values hzero

end LeanEDA.BusStructuralProofs
