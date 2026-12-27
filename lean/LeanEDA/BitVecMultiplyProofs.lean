import LeanEDA.BackendShiftProofs

/-! Pure finite-width arithmetic for the production multiplier's row accumulation. -/
namespace LeanEDA.BitVecMultiplyProofs
open BackendShiftProofs

theorem ofNat_pow_two (width index : Nat) :
    BitVec.ofNat width (2^index) = BitVec.twoPow width index := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem multiply_rows_partial (a b : BitVec width) (count : Nat) :
    (List.range count).foldl (fun acc index =>
      acc + (if b.getLsbD index then a <<< index else 0)) 0 =
      a * BitVec.ofNat width (b.toNat % 2^count) := by
  induction count with
  | zero => simp [Nat.mod_one]
  | succ count ih =>
    rw [List.range_succ,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,ih,partialAmount_succ]
    cases hb : b.getLsbD count
    · simp [hb]
    · simp [hb,BitVec.ofNat_add,BitVec.mul_add,ofNat_pow_two]

theorem multiply_rows (a b : BitVec width) :
    (List.range width).foldl (fun acc index =>
      acc + (if b.getLsbD index then a <<< index else 0)) 0 = a*b := by
  rw [multiply_rows_partial,Nat.mod_eq_of_lt b.isLt]
  simp

end LeanEDA.BitVecMultiplyProofs
