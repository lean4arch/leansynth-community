import LeanEDA.BackendWordProofs

/-! Production word emitters followed by the production linear evaluator.
    Operand values on the right are taken from the original graph, before
    synthesis appends/reuses shared NAND nodes. -/
namespace LeanEDA.BackendWordProofs
open Backend DagProofs

theorem bounded_evaluate_prefix (before after : Circuit) (inputs states : Array Bool)
    (p : Prefix before.nodes after.nodes) (wires : List Wire)
    (hw : Bounded before.nodes.size wires) :
    wires.map (arrayValues (evaluate after inputs states)) =
      wires.map (arrayValues (evaluate before inputs states)) := by
  apply List.map_congr_left
  intro wire hwire
  exact evaluate_prefix before after inputs states p wire (hw wire hwire)

theorem busWord_evaluate_prefix (before after : Circuit) (inputs states : Array Bool)
    (p : Prefix before.nodes after.nodes) (width : Nat) (bus : Bus)
    (hb : Bounded before.nodes.size bus.bits.toList) :
    busWord width bus (arrayValues (evaluate after inputs states)) =
      busWord width bus (arrayValues (evaluate before inputs states)) := by
  unfold busWord
  rw [bounded_evaluate_prefix before after inputs states p bus.bits.toList hb]

/-- Arbitrary-width addition under the actual evaluator, with original-graph
    operands and carry input. The success premise accounts for node budgets. -/
theorem add_evaluate_from_original (a b : Bus) (cin : Wire)
    {before after : Builder} {out : Bus}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList) (hc : cin < before.circuit.nodes.size)
    (run : add a b cin before = .ok (out,after)) (inputs states : Array Bool) :
    busWord (max a.width b.width) out (arrayValues (evaluate after.circuit inputs states)) =
      busWord (max a.width b.width) (resize a (max a.width b.width))
        (arrayValues (evaluate before.circuit inputs states)) +
      busWord (max a.width b.width) (resize b (max a.width b.width))
        (arrayValues (evaluate before.circuit inputs states)) +
      BitVec.ofNat (max a.width b.width)
        (boolNat (arrayValues (evaluate before.circuit inputs states) cin)) := by
  have h := add_correct a b cin hg ha hb hc run
  have hz : 0 < before.circuit.nodes.size :=
    Nat.lt_of_lt_of_le (by decide : 0 < 2) hg.size_ge_two
  have hab := resize_bounded a (max a.width b.width) ha hz
  have hbb := resize_bounded b (max a.width b.width) hb hz
  rw [h.evaluate_correct inputs states]
  rw [busWord_evaluate_prefix _ _ inputs states h.grows _ _ hab,
    busWord_evaluate_prefix _ _ inputs states h.grows _ _ hbb,
    evaluate_prefix _ _ inputs states h.grows cin hc]

/-- Unsigned comparison under the actual evaluator, reading both original buses. -/
theorem less_evaluate_from_original (a b : Bus) {before after : Builder} {out : Wire}
    (hg : Good before) (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : less a b before = .ok (out,after)) (inputs states : Array Bool) :
    arrayValues (evaluate after.circuit inputs states) out =
      decide (bitsValue ((resize a (max a.width b.width)).bits.toList.map
          (arrayValues (evaluate before.circuit inputs states))) <
        bitsValue ((resize b (max a.width b.width)).bits.toList.map
          (arrayValues (evaluate before.circuit inputs states)))) := by
  have h := less_bus_correct a b hg ha hb run
  have hz : 0 < before.circuit.nodes.size :=
    Nat.lt_of_lt_of_le (by decide : 0 < 2) hg.size_ge_two
  have hab := resize_bounded a (max a.width b.width) ha hz
  have hbb := resize_bounded b (max a.width b.width) hb hz
  rw [h.correct _ (evaluate_realizes _ _ _ h.good.topological)]
  rw [bounded_evaluate_prefix _ _ inputs states h.grows _ hab,
    bounded_evaluate_prefix _ _ inputs states h.grows _ hbb]

/-- Vector MUX under the actual evaluator, reading the original selector/buses. -/
theorem select_evaluate_from_original (select : Wire) (a b : Bus)
    {before after : Builder} {out : Bus}
    (hg : Good before) (hs : select < before.circuit.nodes.size)
    (ha : Bounded before.circuit.nodes.size a.bits.toList)
    (hb : Bounded before.circuit.nodes.size b.bits.toList)
    (run : Backend.select select a b before = .ok (out,after)) (inputs states : Array Bool) :
    busWord (max a.width b.width) out (arrayValues (evaluate after.circuit inputs states)) =
      if arrayValues (evaluate before.circuit inputs states) select then
        busWord (max a.width b.width) (resize a (max a.width b.width))
          (arrayValues (evaluate before.circuit inputs states))
      else busWord (max a.width b.width) (resize b (max a.width b.width))
          (arrayValues (evaluate before.circuit inputs states)) := by
  have h := select_bus_correct select a b hg hs ha hb run
  have hz : 0 < before.circuit.nodes.size :=
    Nat.lt_of_lt_of_le (by decide : 0 < 2) hg.size_ge_two
  have hab := resize_bounded a (max a.width b.width) ha hz
  have hbb := resize_bounded b (max a.width b.width) hb hz
  rw [h.evaluate_correct inputs states]
  rw [busWord_evaluate_prefix _ _ inputs states h.grows _ _ hab,
    busWord_evaluate_prefix _ _ inputs states h.grows _ _ hbb,
    evaluate_prefix _ _ inputs states h.grows select hs]

end LeanEDA.BackendWordProofs
