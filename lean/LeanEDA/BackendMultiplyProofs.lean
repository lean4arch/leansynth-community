import LeanEDA.BitVecMultiplyProofs
import LeanEDA.ArrayUpdateProofs

/-! Refinement of the actual nested-loop shift-and-add multiplier. -/
namespace LeanEDA.BackendMultiplyProofs

open Backend Synth DagProofs BackendWordProofs BackendBusProofs
open BackendBitwiseProofs BusStructuralProofs BackendShiftProofs LoweringProofs

def rowStep (a b : Bus) (bit : Nat) (term : Array Wire) (index : Nat) : Build (Array Wire) :=
  (fun wire => term.set! index wire) <$> and2 a.bits[index - bit]! b.bits[bit]!

def multiplyRow (width : Nat) (a b : Bus) (bit : Nat) : Build Bus := do
  let row ← (List.range' bit (width - bit)).foldlM (rowStep a b bit) (Array.replicate width 0)
  return Bus.ofArray row

def multiplyStep (width : Nat) (a b : Bus) (acc : Bus) (bit : Nat) : Build Bus := do
  let row ← multiplyRow width a b bit
  add acc row

structure RowEmission (before after : Builder) (out : Array Wire) (width : Nat)
    (meaning : (Wire → Bool) → Array Bool) : Prop where
  good : Good after
  grows : Prefix before.circuit.nodes after.circuit.nodes
  bounds : Bounded after.circuit.nodes.size out.toList
  size_eq : out.size = width
  correct : ∀ values, Realizes after.circuit.nodes values → out.map values = meaning values

theorem set_bounded (xs : Array Wire) (index wire : Nat) {limit : Nat}
    (hb : Bounded limit xs.toList) (hw : wire < limit) :
    Bounded limit (xs.set! index wire).toList := by
  intro value hv
  have hm : value ∈ xs.setIfInBounds index wire := Array.mem_toList_iff.mp hv
  rcases Array.mem_or_eq_of_mem_setIfInBounds hm with old | rfl
  · exact hb value (Array.mem_toList_iff.mpr old)
  · exact hw

theorem rowStep_run (a b : Bus) (bit index : Nat) (term : Array Wire) (before : Builder) :
    rowStep a b bit term index before =
      match and2 a.bits[index - bit]! b.bits[bit]! before with
      | .error error => .error error
      | .ok (wire, after) => .ok (term.set! index wire, after) := by
  rw [rowStep, run_map]
  cases and2 a.bits[index - bit]! b.bits[bit]! before with
  | error error => rfl
  | ok result => cases result; rfl

theorem row_foldlM_cons_run (f : Array Wire → Nat → Build (Array Wire))
    (term : Array Wire) (index : Nat) (indices : List Nat) (before : Builder) :
    ((index :: indices).foldlM f term) before =
      match f term index before with
      | .error error => .error error
      | .ok (next, mid) => (indices.foldlM f next) mid := by
  rw [List.foldlM_cons, run_bind]
  cases f term index before with
  | error error => rfl
  | ok result => cases result; rfl

/-- Every actual row write emits the proved AND cell and preserves the complete
    mapped array semantics through subsequent shared-graph construction. -/
theorem row_fold_correct (width : Nat) (a b : Bus) (bit : Nat) (indices : List Nat)
    (term : Array Wire) {before after : Builder} {out : Array Wire}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (ht : Bounded before.circuit.nodes.size term.toList)
    (hwa : a.width = width) (hwb : b.width = width) (hwt : term.size = width)
    (hk : bit < width) (hi : ∀ index ∈ indices, bit ≤ index ∧ index < width)
    (run : (indices.foldlM (rowStep a b bit) term) before = .ok (out, after)) :
    RowEmission before after out width (fun values =>
      indices.foldl (fun row index =>
        row.set! index (values a.bits[index - bit]! && values b.bits[bit]!)) (term.map values)) := by
  induction indices generalizing term before with
  | nil =>
    change Except.ok (term, before) = .ok (out, after) at run
    cases run
    exact ⟨hg, Prefix.refl _, ht, hwt, fun _ _ => rfl⟩
  | cons index indices ih =>
    rw [row_foldlM_cons_run, rowStep_run] at run
    have hib := hi index (by simp)
    have hab := bounded_getElem! a ha (by omega : index - bit < a.width)
    have hbb := bounded_getElem! b hb (by omega : bit < b.width)
    cases hr : and2 a.bits[index - bit]! b.bits[bit]! before with
    | error error => simp [hr] at run
    | ok result =>
      rcases result with ⟨wire, mid⟩
      have cell := and2_correct hg hab hbb hr
      have ht' := set_bounded term index wire (Bounded.mono cell.grows.size_le ht) cell.bound
      have tail := ih (term.set! index wire) cell.good (Bounded.mono cell.grows.size_le ha)
        (Bounded.mono cell.grows.size_le hb) ht' (by simpa using hwt)
        (fun i hm => hi i (List.mem_cons_of_mem index hm)) (by simpa only [hr] using run)
      refine ⟨tail.good, cell.grows.trans tail.grows, tail.bounds, tail.size_eq, ?_⟩
      intro values hv
      rw [tail.correct values hv]
      simp only [Array.set!_eq_setIfInBounds, Array.map_setIfInBounds,
        cell.correct values (Realizes.prefix tail.grows hv), List.foldl_cons]

theorem multiplyRow_run (width : Nat) (a b : Bus) (bit : Nat) (before : Builder) :
    multiplyRow width a b bit before =
      match (List.range' bit (width - bit)).foldlM (rowStep a b bit) (Array.replicate width 0) before with
      | .error error => .error error
      | .ok (term, after) => .ok (Bus.ofArray term, after) := by
  simp only [multiplyRow, run_map, run_bind, run_pure]
  cases (List.range' bit (width - bit)).foldlM (rowStep a b bit) (Array.replicate width 0) before with
  | error error => rfl
  | ok result => cases result; rfl

/-- Definitional connection to both nested production loops and their real
    array writes. The executable backend is not replaced by a specification. -/
theorem multiply_eq_foldlM (a b : Bus) :
    multiply a b =
      (List.range (max a.width b.width)).foldlM
        (multiplyStep (max a.width b.width) (resize a (max a.width b.width))
          (resize b (max a.width b.width))) (literal (max a.width b.width) 0) := by
  simp [multiply, multiplyStep, multiplyRow, rowStep, Std.Range.forIn_eq_forIn_range',
    List.forIn_yield_eq_foldlM, Std.Range.size, List.range_eq_range', ← map_bind]
  congr 1
  funext acc bit
  simp [multiplyStep, multiplyRow, rowStep]
  rfl

theorem multiplyRow_correct (width : Nat) (a b : Bus) (bit : Nat)
    {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (hwa : a.width = width) (hwb : b.width = width) (hk : bit < width)
    (run : multiplyRow width a b bit before = .ok (out, after)) :
    BusEmission before after out width (fun values =>
      if values b.bits[bit]! then busWord width a values <<< bit else 0) := by
  rw [multiplyRow_run] at run
  cases hr : (List.range' bit (width - bit)).foldlM (rowStep a b bit)
      (Array.replicate width 0) before with
  | error error => simp [hr] at run
  | ok result =>
    rcases result with ⟨term, finish⟩
    simp only [hr] at run
    cases run
    have hz : 0 < before.circuit.nodes.size := by have := hg.size_ge_two; omega
    have initial : Bounded before.circuit.nodes.size (Array.replicate width 0).toList := by
      intro wire hw
      have he : wire = 0 := by simpa using (List.eq_of_mem_replicate hw)
      simpa [he] using hz
    have inRange : ∀ index ∈ List.range' bit (width - bit), bit ≤ index ∧ index < width := by
      intro index hi
      obtain ⟨offset, hbound, he⟩ := List.mem_range'.mp hi
      simp only [Nat.one_mul] at he
      omega
    have row := row_fold_correct width a b bit _ _ hg ha hb initial hwa hwb (by simp) hk inRange hr
    refine ⟨row.good, row.grows, row.bounds, row.size_eq, ?_⟩
    intro values hv
    have hzero : values 0 = false := hv 0 (.const false) row.good.zero
    simp only [busWord, bits_ofArray]
    rw [← Array.toList_map, row.correct values hv]
    simpa [hzero] using ArrayUpdateProofs.row_bits_value width a b bit values hwa

theorem multiplyStep_run (width : Nat) (a b acc : Bus) (bit : Nat) (before : Builder) :
    multiplyStep width a b acc bit before =
      match multiplyRow width a b bit before with
      | .error error => .error error
      | .ok (row, mid) => add acc row 0 mid := by
  rw [multiplyStep, run_bind]
  cases multiplyRow width a b bit before with
  | error error => rfl
  | ok result => cases result; rfl

theorem multiplyStep_correct (width : Nat) (a b acc : Bus) (bit : Nat)
    {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (hc : Bounded before.circuit.nodes.size acc.bits.toList)
    (hwa : a.width = width) (hwb : b.width = width) (hwc : acc.width = width) (hk : bit < width)
    (run : multiplyStep width a b acc bit before = .ok (out, after)) :
    BusEmission before after out width (fun values =>
      busWord width acc values + (if values b.bits[bit]! then busWord width a values <<< bit else 0)) := by
  rw [multiplyStep_run] at run
  cases hr : multiplyRow width a b bit before with
  | error error => simp [hr] at run
  | ok result =>
    rcases result with ⟨row, mid⟩
    have hp := multiplyRow_correct width a b bit hg ha hb hwa hwb hk hr
    have hzero : 0 < mid.circuit.nodes.size := by have := hp.good.size_ge_two; omega
    have added := BackendBusProofs.add_bus_correct acc row 0 hp.good
      (Bounded.mono hp.grows.size_le hc) hp.bounds hzero (by simpa only [hr] using run)
    have hwidth : max acc.width row.width = width := by simp [hwc, hp.width_eq]
    rw [hwidth] at added
    refine ⟨added.good, hp.grows.trans added.grows, added.bounds, added.width_eq, ?_⟩
    intro values hv
    have hz : values 0 = false := hv 0 (.const false) added.good.zero
    simpa [hp.correct values (Realizes.prefix added.grows hv), hz, boolNat] using added.correct values hv

theorem multiply_fold_correct (width : Nat) (a b acc : Bus) (indices : List Nat)
    {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (hc : Bounded before.circuit.nodes.size acc.bits.toList)
    (hwa : a.width = width) (hwb : b.width = width) (hwc : acc.width = width)
    (hi : ∀ index ∈ indices, index < width)
    (run : (indices.foldlM (multiplyStep width a b) acc) before = .ok (out, after)) :
    BusEmission before after out width (fun values =>
      indices.foldl (fun value index =>
        value + (if values b.bits[index]! then busWord width a values <<< index else 0))
        (busWord width acc values)) := by
  induction indices generalizing acc before with
  | nil =>
    change Except.ok (acc, before) = .ok (out, after) at run
    cases run
    exact ⟨hg, Prefix.refl _, hc, hwc, fun _ _ => rfl⟩
  | cons index indices ih =>
    rw [bus_foldlM_cons_run] at run
    cases hr : multiplyStep width a b acc index before with
    | error error => simp [hr] at run
    | ok result =>
      rcases result with ⟨next, mid⟩
      have cell := multiplyStep_correct width a b acc index hg ha hb hc hwa hwb hwc
        (hi index (by simp)) hr
      have tail := ih next cell.good (Bounded.mono cell.grows.size_le ha)
        (Bounded.mono cell.grows.size_le hb) cell.bounds cell.width_eq
        (fun i hm => hi i (List.mem_cons_of_mem index hm)) (by simpa only [hr] using run)
      refine ⟨tail.good, cell.grows.trans tail.grows, tail.bounds, tail.width_eq, ?_⟩
      intro values hv
      rw [tail.correct values hv, cell.correct values (Realizes.prefix tail.grows hv)]
      rfl

/-- Arbitrary-width modular multiplication by the actual public backend, including
    operand resizing, both nested loops, real AND cells and real shared adders. -/
theorem multiply_correct (a b : Bus) {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : multiply a b before = .ok (out, after)) :
    BusEmission before after out (max a.width b.width) (fun values =>
      busWord (max a.width b.width) a values * busWord (max a.width b.width) b values) := by
  let width := max a.width b.width
  let ar := resize a width
  let br := resize b width
  have hwa : ar.width = width := by simp [ar]
  have hwb : br.width = width := by simp [br]
  have hz : 0 < before.circuit.nodes.size := by have := hg.size_ge_two; omega
  have hab := resize_bounded a width ha hz
  have hbb := resize_bounded b width hb hz
  have initial := literal_bounded width 0 hg.size_ge_two
  rw [multiply_eq_foldlM] at run
  change (List.range width).foldlM (multiplyStep width ar br) (literal width 0) before =
    .ok (out, after) at run
  have hp := multiply_fold_correct width ar br (literal width 0) (List.range width)
    hg hab hbb initial hwa hwb (by simp [literal]) (fun _ hi => List.mem_range.mp hi) run
  refine ⟨hp.good, hp.grows, hp.bounds, hp.width_eq, ?_⟩
  intro values hv
  have hzero : values 0 = false := hv 0 (.const false) hp.good.zero
  have hone : values 1 = true := hv 1 (.const true) hp.good.one
  rw [hp.correct values hv, literal_value width 0 values hzero hone]
  have he : (List.range width).foldl (fun value index =>
      value + (if values br.bits[index]! then busWord width ar values <<< index else 0)) (0 : BitVec width) =
      (List.range width).foldl (fun value index =>
        value + (if (busWord width br values).getLsbD index then busWord width ar values <<< index else 0)) (0 : BitVec width) := by
    apply foldl_congr_on
    intro acc index hi
    rw [busWord_bit width br values hwb index (List.mem_range.mp hi)]
  have hm := BitVecMultiplyProofs.multiply_rows (busWord width ar values) (busWord width br values)
  simp only [BitVec.ofNat_eq_ofNat] at he hm ⊢
  rw [he, hm]
  exact congrArg₂ (· * ·) (busWord_resize width a values hzero) (busWord_resize width b values hzero)

theorem compileMultiply_correct (width : Nat) (a b : Bus)
    {before after : Builder} {out : Bus}
    (hg : Good before) (hwa : a.width = width) (hwb : b.width = width)
    (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : compileBinary .mul a b before = .ok (out, after)) :
    BusEmission before after out width (fun values =>
      binaryValue .mul (busWord width a values) (busWord width b values)) := by
  have hp := multiply_correct a b hg ha hb run
  have hwidth : max a.width b.width = width := by simp [hwa, hwb]
  rw [hwidth] at hp
  exact hp

end LeanEDA.BackendMultiplyProofs
