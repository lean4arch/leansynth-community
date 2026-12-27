import LeanEDA.LoweringSpec
import LeanEDA.BackendBitwiseProofs
import LeanEDA.BackendCompareProofs
import LeanEDA.BackendShiftProofs
import LeanEDA.BackendMultiplyProofs

/-!
# Concrete, proof-backed primitive rules for recursive Word IR lowering

Every enabled operation below is justified by its production implementation,
including its intermediate arrays and graph extension. Every operator currently
represented by the typed Word IR has a concrete implementation proof.
-/
namespace LeanEDA.LoweringProofs
open Backend Synth DagProofs BackendWordProofs BackendBusProofs BusStructuralProofs
open BackendBitwiseProofs BackendCompareProofs BackendShiftProofs

theorem emission_congr {before after : Builder} {out : Bus} {width : Nat}
    {meaning result : (Wire → Bool) → BitVec width}
    (h : BusEmission before after out width meaning)
    (same : ∀ values, Realizes after.circuit.nodes values → meaning values = result values) :
    BusEmission before after out width result :=
  ⟨h.good,h.grows,h.bounds,h.width_eq,fun values hv => (h.correct values hv).trans (same values hv)⟩

theorem binary_width_transport (width : Nat) (a b : Bus)
    (hw : width = max a.width b.width)
    (op : (width : Nat) → BitVec width → BitVec width → BitVec width)
    {before after : Builder} {out : Bus}
    (h : BusEmission before after out (max a.width b.width) (fun values =>
      op _ (busWord _ a values) (busWord _ b values))) :
    BusEmission before after out width (fun values =>
      op width (busWord width a values) (busWord width b values)) := by
  subst width
  exact h

theorem compileUnary_correct (op : WordIR.UnaryOp) (width : Nat) (a : Bus)
    {before after : Builder} {out : Bus} (hg : Good before)
    (haw : a.width = width) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (run : compileUnary op width a before = .ok (out,after)) :
    BusEmission before after out width (fun values => unaryValue op (busWord width a values)) := by
  cases op with
  | bnot => exact unary_inv_correct_at width a haw.symm hg ha run
  | neg =>
    have hl := literal_bounded width 0 hg.size_ge_two
    have h := binary_width_transport width (literal width 0) a (by simp [haw])
      (fun _ a b => a-b) (sub_correct (literal width 0) a hg hl ha run)
    apply emission_congr h
    intro values hv
    have hz : values 0 = false := hv 0 (.const false) h.good.zero
    have ho : values 1 = true := hv 1 (.const true) h.good.one
    rw [literal_value width 0 values hz ho]
    simp [unaryValue,WordIR.Expr.eval]

def verifiedFeatures : Features where
  unary := fun _ => true
  binary := fun _ => true
  compare := fun _ _ => true
  reduce := fun _ => true
  shift := fun _ _ => true

theorem compileBinary_verified (op : WordIR.BinOp) (enabled : verifiedFeatures.binary op = true)
    (width : Nat) (a b : Bus) {before after : Builder} {out : Bus}
    (hg : Good before) (haw : a.width = width) (hbw : b.width = width)
    (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : compileBinary op a b before = .ok (out,after)) :
    BusEmission before after out width (fun values =>
      binaryValue op (busWord width a values) (busWord width b values)) := by
  have hw : width = max a.width b.width := by simp [haw,hbw]
  cases op with
  | add =>
    have hz := Nat.lt_of_lt_of_le (by decide : 0 < 2) hg.size_ge_two
    have h := add_correct_at width a b 0 hw hg ha hb hz run
    apply emission_congr h
    intro values hv
    have hzv : values 0 = false := hv 0 (.const false) h.good.zero
    simp [hzv,boolNat,binaryValue,WordIR.Expr.eval]
  | sub =>
    exact binary_width_transport width a b hw (fun _ a b => a-b) (sub_correct a b hg ha hb run)
  | mul =>
    exact BackendMultiplyProofs.compileMultiply_correct width a b hg haw hbw ha hb run
  | band =>
    exact binary_width_transport width a b hw (fun _ a b => a &&& b) (binary_and_correct a b hg ha hb run)
  | bor =>
    exact binary_width_transport width a b hw (fun _ a b => a ||| b) (binary_or_correct a b hg ha hb run)
  | bxor =>
    exact binary_width_transport width a b hw (fun _ a b => a ^^^ b) (binary_xor_correct a b hg ha hb run)

theorem compileReduce_wordIR_correct (op : WordIR.Reduction) (width : Nat) (a : Bus)
    {before after : Builder} {out : Bus} (hg : Good before)
    (haw : a.width = width) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (run : compileReduce op a before = .ok (out,after)) :
    BusEmission before after out 1 (fun values => reduceValue op (busWord width a values)) := by
  have h := BackendBitwiseProofs.compileReduce_correct op a hg ha run
  apply emission_congr h
  intro values hv
  subst width
  rw [← busWord_bits a values]
  cases op <;> rfl

/-- No primitive specification is an assumed premise: every enabled field is
    discharged by an actual backend implementation theorem. -/
theorem verifiedPrimitiveRules : PrimitiveRules verifiedFeatures where
  unary := fun op _ width a {_ _ _} hg haw ha run => compileUnary_correct op width a hg haw ha run
  binary := compileBinary_verified
  compare := fun op signed _ width a b {_ _ _} hg haw hbw ha hb run =>
    BackendCompareProofs.compileCompare_correct op signed width a b hg haw hbw ha hb run
  reduce := fun op _ width a {_ _ _} hg haw ha run => compileReduce_wordIR_correct op width a hg haw ha run
  shift := fun left arithmetic _ width amountWidth a b {_ _ _} hg haw hbw ha hb run =>
    BackendShiftProofs.compileShift_correct left arithmetic width amountWidth a b hg haw hbw ha hb run

end LeanEDA.LoweringProofs
