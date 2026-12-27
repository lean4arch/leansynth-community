import LeanEDA.BackendShiftProofs

/-! Pure array update semantics used by the production multiplier's inner loop. -/
namespace LeanEDA.ArrayUpdateProofs
open Backend BackendWordProofs BackendBusProofs BackendBitwiseProofs

theorem fold_set_size (indices : List Nat) (f : Nat → α) (initial : Array α) :
    (indices.foldl (fun arr j => arr.set! j (f j)) initial).size = initial.size := by
  induction indices generalizing initial with
  | nil => rfl
  | cons j indices ih => simpa only [List.foldl_cons,Array.set!_eq_setIfInBounds,Array.size_setIfInBounds] using ih (initial.set! j (f j))

theorem fold_set_getD (indices : List Nat) (f : Nat → Bool) (initial : Array Bool)
    (i : Nat) (hi : i < initial.size) :
    ((indices.foldl (fun arr j => arr.set! j (f j)) initial)[i]?).getD false =
      if i ∈ indices then f i else initial[i]?.getD false := by
  induction indices generalizing initial with
  | nil => simp
  | cons j indices ih =>
    rw [List.foldl_cons,ih _ (by simpa using hi)]
    by_cases hm : i ∈ indices
    · simp [hm]
    · by_cases he : i = j
      · subst j
        simp [hm,hi,Array.getElem?_setIfInBounds]
      · simp [hm,he,Ne.symm he,Array.getElem?_setIfInBounds]

theorem mem_row_range (k width i : Nat) (hi : i < width) :
    i ∈ List.range' k (width-k) ↔ k ≤ i := by
  rw [List.mem_range']
  constructor
  · rintro ⟨n,_,hn⟩
    simp only [Nat.one_mul] at hn
    omega
  · intro hk
    exact ⟨i-k,by omega,by simp only [Nat.one_mul]; omega⟩

theorem row_bits_value (width : Nat) (a b : Bus) (k : Nat) (values : Wire → Bool)
    (hwa : a.width = width) :
    BitVec.ofNat width (bitsValue
      (((List.range' k (width-k)).foldl
        (fun arr j => arr.set! j (values a.bits[j-k]! && values b.bits[k]!))
        (Array.replicate width false)).toList)) =
      if values b.bits[k]! then busWord width a values <<< k else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ofNat,bitsValue_testBit]
  simp only [hi,decide_true,Bool.true_and,List.getD_eq_getElem?_getD,Array.getElem?_toList]
  rw [fold_set_getD _ _ _ i (by simpa using hi)]
  simp only [mem_row_range k width i hi]
  have hbase : (Array.replicate width false)[i]?.getD false = false := by simp [hi]
  rw [hbase]
  by_cases hb : values b.bits[k]! = true
  · simp only [hb,if_true,Bool.and_true,BitVec.getLsbD_shiftLeft,hi,decide_true,Bool.true_and]
    by_cases hk : k ≤ i
    · have hsub : i-k < width := by omega
      rw [if_pos hk,show decide (i < k) = false by simp [Nat.not_lt_of_ge hk],Bool.not_false,Bool.true_and]
      exact (busWord_bit width a values hwa (i-k) hsub).symm
    · have hik : i < k := by omega
      simp [hk,hik]
  · have hb' : values b.bits[k]! = false := by cases he : values b.bits[k]! <;> simp_all
    simp [hb']

end LeanEDA.ArrayUpdateProofs
