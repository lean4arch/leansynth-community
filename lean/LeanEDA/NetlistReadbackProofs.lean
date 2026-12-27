import LeanEDA.NetlistReadback
import LeanEDA.DeadCodeProofs
import LeanEDA.CombinationalModuleProofs

/-! Kernel-checked structural and relational semantic contracts for the actual
readback checker. The parser is a separate strict executable grammar; this file
does not assert a complete IEEE text-to-semantics theorem. -/
namespace LeanEDA.NetlistReadback
open Backend DagProofs DeadCode

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem topologyOK_sound {nodes : Array Node} (checked : topologyOK nodes = true) :
    Topological nodes := by
  intro i a b lookup
  unfold topologyOK at checked
  have one := List.all_eq_true.mp checked i (List.mem_range.mpr (lookup_bound lookup))
  simpa only [lookup,decide_eq_true_eq] using one

theorem check_sound (c : Circuit) (text : String)
    (checked : check c text = .ok ()) :
    topologyOK c.nodes = true ∧ ∃ doc, parse text = .ok doc ∧ doc = project c := by
  cases ht : topologyOK c.nodes with
  | false =>
    simp only [check,ht,Bool.false_eq_true,not_false_eq_true,if_true] at checked
    change (Except.error "netlist-readback: reference circuit is not topological" : Except String Unit) = .ok () at checked
    cases checked
  | true =>
    refine ⟨rfl,?_⟩
    cases hp : parse text with
    | error message =>
      simp only [check,ht,hp,Bool.true_eq_false,not_false_eq_true,if_false] at checked
      change (Except.error message : Except String Unit) = .ok () at checked
      cases checked
    | ok doc =>
      by_cases he : doc = project c
      · exact ⟨doc,rfl,he⟩
      · simp only [check,ht,hp,he,Bool.true_eq_false,not_false_eq_true,if_true,if_false,Bind.bind,Except.bind,Pure.pure,Except.pure] at checked
        change (Except.error "netlist-readback: parsed artifact differs from circuit live projection" : Except String Unit) = .ok () at checked
        cases checked

theorem Certified.topological_circuit {c : Circuit} {text : String}
    (certified : Certified c text) : Topological c.nodes :=
  topologyOK_sound certified.topological

theorem project_member (c : Circuit) {i : Nat} {node : Node}
    (lookup : c.nodes[i]? = some node) (kept : emitted (liveNodes c) i node = true) :
    (⟨i,nodeView node⟩ : Entry) ∈ (project c).nodes.toList := by
  simp only [project,List.toList_toArray]
  apply List.mem_filterMap.mpr
  refine ⟨(node,i),?_,?_⟩
  · simpa only [List.mk_mem_zipIdx_iff_getElem?,Array.getElem?_toList] using lookup
  · simp only [kept,if_true]

theorem project_member_inv (c : Circuit) {entry : Entry}
    (member : entry ∈ (project c).nodes.toList) :
    ∃ node, c.nodes[entry.id]? = some node ∧ entry.node = nodeView node := by
  simp only [project,List.toList_toArray,List.mem_filterMap] at member
  obtain ⟨⟨node,i⟩,mem,he⟩ := member
  cases hk : emitted (liveNodes c) i node with
  | false => simp only [hk,if_false] at he; contradiction
  | true =>
    simp only [hk,if_true,Option.some.injEq] at he
    subst entry
    refine ⟨node,?_,rfl⟩
    simpa only [List.mk_mem_zipIdx_iff_getElem?,Array.getElem?_toList] using mem

theorem nodeView_holds (values : Nat → Bool) (i : Nat) (node : Node) :
    Entry.Holds values ⟨i,nodeView node⟩ ↔ NodeHolds values i node := by
  cases node <;> rfl

theorem project_realizes (c : Circuit) (values : Nat → Bool)
    (realizes : DagProofs.Realizes c.nodes values) :
    (project c).Realizes values := by
  intro entry member
  obtain ⟨node,lookup,shape⟩ := project_member_inv c member
  have result := realizes entry.id node lookup
  cases entry with
  | mk i view =>
    cases shape
    exact (nodeView_holds values i node).mpr result

theorem project_partialRealizes (c : Circuit) (values : Nat → Bool)
    (realizes : (project c).Realizes values) :
    PartialRealizes c.nodes (liveNodes c) values := by
  intro i node lookup live
  have kept : emitted (liveNodes c) i node = true := by
    simp only [emitted,Live] at *
    rw [live]
    rfl
  exact (nodeView_holds values i node).mp (realizes _ (project_member c lookup kept))

theorem project_leaves (c : Circuit) (left right : Nat → Bool)
    (leaves : (project c).LeavesAgree left right) :
    DeadCode.LeavesAgree c.nodes (liveNodes c) left right := by
  intro i node lookup live
  have kept : emitted (liveNodes c) i node = true := by
    simp only [emitted,Live] at *
    rw [live]
    rfl
  have result := leaves _ (project_member c lookup kept)
  cases node <;> exact result

theorem Certified.realizes_evaluate {c : Circuit} {text : String}
    (certified : Certified c text) (inputs states : Array Bool) :
    certified.document.Realizes (arrayValues (Backend.evaluate c inputs states)) := by
  rw [certified.exact]
  exact project_realizes c _ (evaluate_realizes c inputs states certified.topological_circuit)

theorem Document.LeavesAgree.refl (doc : Document) (values : Nat → Bool) :
    doc.LeavesAgree values values := by
  intro entry member
  cases entry.node <;> simp

private def bindings (port : Port) : List OutputBit :=
  port.bus.bits.toList.zipIdx.map fun (wire,bit) => ⟨port.name,bit,wire⟩

private theorem bindings_length (port : Port) :
    (bindings port).length = port.bus.width := by
  simp [bindings,Bus.bits]

private theorem bindings_values (port : Port) (values : Nat → Bool) :
    (bindings port).map (fun binding => values binding.wire) = port.bus.bits.toList.map values := by
  simp only [bindings,List.map_map]
  change (port.bus.bits.toList.zipIdx.map (values ∘ Prod.fst)) = _
  rw [← List.map_map,List.zipIdx_map_fst]

private theorem outputValuesAux_project (ports : List Port) (suffix : List OutputBit)
    (values : Nat → Bool) :
    outputValuesAux (ports.map fun p => ⟨p.name,p.bus.width⟩)
      (ports.flatMap bindings ++ suffix) values =
    ports.map (fun p => (p.name,p.bus.width,(p.bus.value values).toNat)) := by
  induction ports with
  | nil => rfl
  | cons port rest ih =>
    simp only [List.map_cons,List.flatMap_cons,List.append_assoc,outputValuesAux]
    have take : (bindings port ++ (rest.flatMap bindings ++ suffix)).take port.bus.width = bindings port := by
      rw [← bindings_length port]
      simp
    have drop : (bindings port ++ (rest.flatMap bindings ++ suffix)).drop port.bus.width = rest.flatMap bindings ++ suffix := by
      rw [← bindings_length port]
      simp
    rw [take,drop,bindings_values,ih]
    rfl

theorem project_outputValues (c : Circuit) (values : Nat → Bool) :
    (project c).outputValues values =
    c.outputs.toList.map (fun p => (p.name,p.bus.width,(p.bus.value values).toNat)) := by
  change outputValuesAux ((c.outputs.map fun p => ⟨p.name,p.bus.width⟩).toList)
    ((c.outputs.toList.flatMap bindings).toArray.toList) values = _
  rw [Array.toList_map,List.toList_toArray]
  simpa only [List.append_nil] using outputValuesAux_project c.outputs.toList [] values

theorem Certified.outputs_correct {c : Circuit} {text : String}
    (certified : Certified c text) (inputs states : Array Bool) (values : Nat → Bool)
    (realizes : certified.document.Realizes values)
    (leaves : certified.document.LeavesAgree values (arrayValues (Backend.evaluate c inputs states)))
    (bounds : ∀ port ∈ c.outputs, ∀ wire ∈ port.bus.bits, wire < c.nodes.size) :
    certified.document.outputValues values =
      CombinationalModuleProofs.outputObservations c inputs states := by
  rw [certified.exact] at realizes leaves ⊢
  rw [project_outputValues]
  apply List.map_congr_left
  intro port member
  have hm : port ∈ c.outputs := by simpa using member
  have bits : port.bus.bits.toList.map values =
      port.bus.bits.toList.map (arrayValues (Backend.evaluate c inputs states)) := by
    apply List.map_congr_left
    intro wire hw
    have hw' : wire ∈ port.bus.bits := by simpa using hw
    exact live_evaluate_eq c (liveNodes c) certified.topological_circuit
      (liveNodes_closed c certified.topological_circuit) inputs states values
      (project_partialRealizes c values realizes) (project_leaves c _ _ leaves)
      wire (bounds port hm wire hw') (liveNodes_output c port hm wire hw' (bounds port hm wire hw'))
  change (port.name,port.bus.width,(port.bus.value values).toNat) = _
  simp only [Bus.value,bits,CombinationalModuleProofs.portValue,BackendWordProofs.busWord]

theorem Certified.model_exists {c : Circuit} {text : String}
    (certified : Certified c text) (inputs states : Array Bool) :
    ∃ values, certified.document.Realizes values ∧
      certified.document.LeavesAgree values (arrayValues (Backend.evaluate c inputs states)) :=
  ⟨_,certified.realizes_evaluate inputs states,Document.LeavesAgree.refl _ _⟩

end LeanEDA.NetlistReadback
