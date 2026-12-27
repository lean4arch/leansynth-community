import LeanEDA.BusStructuralProofs

/-! A small, independent bridge from one-bit word values to mux control wires. -/
namespace LeanEDA.BusConditionProofs
open Backend DagProofs BackendWordProofs BackendBusProofs BusStructuralProofs

theorem busWord_bit (width : Nat) (bus : Bus) (values : Wire → Bool)
    (hw : bus.width = width) (i : Nat) (hi : i < width) :
    (busWord width bus values).getLsbD i = values bus.bits[i]! := by
  have hb : i < bus.bits.size := by simpa [Bus.bits,hw] using hi
  rw [busWord_getLsbD]
  simp only [hi,decide_true,Bool.true_and,List.getD_eq_getElem?_getD,List.getElem?_map,
    Array.getElem?_toList,Array.getElem?_eq_getElem hb,getElem!_pos bus.bits i hb]
  rfl

theorem oneBit_condition (a : Bus) (values : Wire → Bool) (hw : a.width = 1) :
    values a.bits[0]! = ((busWord 1 a values).toNat != 0) := by
  rw [← busWord_bit 1 a values hw 0 (by decide),← BitVec.testBit_toNat]
  have hbound : (busWord 1 a values).toNat < 2 := (busWord 1 a values).isLt
  have hcases : (busWord 1 a values).toNat = 0 ∨ (busWord 1 a values).toNat = 1 := by omega
  rcases hcases with h | h <;> simp [h]

end LeanEDA.BusConditionProofs
