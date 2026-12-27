import LeanEDA.DeadCode

/-! Proofs for the production descending liveness pass and masked semantics. -/
namespace LeanEDA.DeadCode
open Backend DagProofs

set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem Live.bound {mask : Array Bool} {wire : Nat} (live : Live mask wire) :
    wire < mask.size := by
  by_cases h : wire < mask.size
  · exact h
  · have absent : mask[wire]? = none := Array.getElem?_eq_none (by omega)
    simp [Live, absent] at live

theorem markLive_size (mask : Array Bool) (wire : Nat) :
    (markLive mask wire).size = mask.size := by simp [markLive]

theorem markLive_self (mask : Array Bool) (wire : Nat) (bound : wire < mask.size) :
    Live (markLive mask wire) wire := by
  simp [Live,markLive,bound]

theorem markLive_other (mask : Array Bool) (wire other : Nat) (ne : wire ≠ other) :
    (markLive mask wire)[other]? = mask[other]? := by simp [markLive,ne]

theorem markLive_mono (mask : Array Bool) (wire other : Nat) (live : Live mask other) :
    Live (markLive mask wire) other := by
  by_cases equal : wire = other
  · subst wire
    exact markLive_self mask other live.bound
  · simpa only [Live,markLive_other mask wire other equal] using live

theorem markDependencies_size (nodes : Array Node) (i : Nat) (mask : Array Bool) :
    (markDependencies nodes i mask).size = mask.size := by
  unfold markDependencies
  split
  · cases hn : nodes[i]? with
    | none => rfl
    | some node => cases node <;> simp [markLive]
  · rfl

theorem markDependencies_mono (nodes : Array Node) (i : Nat) (mask : Array Bool)
    (wire : Nat) (live : Live mask wire) :
    Live (markDependencies nodes i mask) wire := by
  unfold markDependencies
  split
  · cases hn : nodes[i]? with
    | none => exact live
    | some node =>
      cases node with
      | const => exact live
      | input => exact live
      | state => exact live
      | nand a b => exact markLive_mono _ b wire (markLive_mono _ a wire live)
  · exact live

/-- Processing index i cannot add a live node at or above i in a topological graph. -/
theorem markDependencies_above (nodes : Array Node) (topological : Topological nodes)
    (i : Nat) (mask : Array Bool) (wire : Nat) (above : i ≤ wire) :
    (markDependencies nodes i mask)[wire]? = mask[wire]? := by
  unfold markDependencies
  split
  · cases hn : nodes[i]? with
    | none => rfl
    | some node =>
      cases node with
      | const => rfl
      | input => rfl
      | state => rfl
      | nand a b =>
        have parents := topological i a b hn
        rw [markLive_other _ b wire (by omega),markLive_other _ a wire (by omega)]
  · rfl

def ClosedAbove (nodes : Array Node) (cut : Nat) (mask : Array Bool) : Prop :=
  ∀ i a b, nodes[i]? = some (.nand a b) → cut ≤ i → Live mask i →
    Live mask a ∧ Live mask b

theorem markDependencies_closedAbove (nodes : Array Node)
    (topological : Topological nodes) (i : Nat) (mask : Array Bool)
    (size : mask.size = nodes.size) (closed : ClosedAbove nodes (i+1) mask) :
    ClosedAbove nodes i (markDependencies nodes i mask) := by
  intro wire a b hn above live
  have same : Live mask wire := by
    simpa only [Live,markDependencies_above nodes topological i mask wire above] using live
  by_cases equal : wire = i
  · subst wire
    have parents := topological i a b hn
    have bound := lookup_bound hn
    have step : markDependencies nodes i mask = markLive (markLive mask a) b := by
      have isLive : mask[i]?.getD false = true := same
      simp [markDependencies,isLive,hn]
    rw [step]
    exact ⟨markLive_mono _ b a (markLive_self mask a (by omega)),
      markLive_self _ b (by simp only [markLive_size]; omega)⟩
  · have previous := closed wire a b hn (by omega) same
    exact ⟨markDependencies_mono nodes i mask a previous.1,
      markDependencies_mono nodes i mask b previous.2⟩

theorem propagateLive_size (nodes : Array Node) (n : Nat) (mask : Array Bool) :
    (propagateLive nodes n mask).size = mask.size := by
  induction n generalizing mask with
  | zero => rfl
  | succ n ih => simp only [propagateLive,ih,markDependencies_size]

theorem propagateLive_mono (nodes : Array Node) (n : Nat) (mask : Array Bool)
    (wire : Nat) (live : Live mask wire) : Live (propagateLive nodes n mask) wire := by
  induction n generalizing mask with
  | zero => exact live
  | succ n ih =>
    exact ih _ (markDependencies_mono nodes n mask wire live)

theorem propagateLive_closed (nodes : Array Node) (topological : Topological nodes)
    (n : Nat) (mask : Array Bool) (size : mask.size = nodes.size)
    (closed : ClosedAbove nodes n mask) : Closed nodes (propagateLive nodes n mask) := by
  induction n generalizing mask with
  | zero =>
    intro i a b hn live
    exact closed i a b hn (Nat.zero_le i) live
  | succ n ih =>
    exact ih _ ((markDependencies_size nodes n mask).trans size)
      (markDependencies_closedAbove nodes topological n mask size closed)

theorem markRoots_size (roots : List Wire) (mask : Array Bool) :
    (roots.foldl markLive mask).size = mask.size := by
  induction roots generalizing mask with
  | nil => rfl
  | cons root roots ih => simp only [List.foldl_cons,ih,markLive_size]

theorem markRoots_mono (roots : List Wire) (mask : Array Bool) (wire : Nat)
    (live : Live mask wire) : Live (roots.foldl markLive mask) wire := by
  induction roots generalizing mask with
  | nil => exact live
  | cons root roots ih => exact ih _ (markLive_mono mask root wire live)

theorem markRoots_member (roots : List Wire) (mask : Array Bool) (wire : Nat)
    (member : wire ∈ roots) (bound : wire < mask.size) :
    Live (roots.foldl markLive mask) wire := by
  induction roots generalizing mask with
  | nil => simp at member
  | cons root roots ih =>
    rcases List.mem_cons.mp member with same | later
    · subst root
      exact markRoots_mono roots _ wire (markLive_self mask wire bound)
    · exact ih _ later (by simpa only [markLive_size] using bound)

theorem liveNodes_size (c : Circuit) : (liveNodes c).size = c.nodes.size := by
  simp only [liveNodes,propagateLive_size,markRoots_size,Array.size_replicate]

/-- Every in-range output/state-control/initial-value root is retained by the
actual production mask, without assuming it was retained in advance. -/
theorem liveNodes_root (c : Circuit) (wire : Nat) (member : wire ∈ liveRoots c)
    (bound : wire < c.nodes.size) : Live (liveNodes c) wire := by
  unfold liveNodes
  apply propagateLive_mono
  exact markRoots_member _ _ wire member (by simpa using bound)

/-- One descending pass closes all NAND dependencies of the actual root set. -/
theorem liveNodes_closed (c : Circuit) (topological : Topological c.nodes) :
    Closed c.nodes (liveNodes c) := by
  apply propagateLive_closed c.nodes topological
  · simp only [markRoots_size,Array.size_replicate]
  · intro i a b hn beyond _
    have bound := lookup_bound hn
    omega

theorem liveNodes_output (c : Circuit) (port : Port) (portMember : port ∈ c.outputs)
    (wire : Nat) (wireMember : wire ∈ port.bus.bits) (bound : wire < c.nodes.size) :
    Live (liveNodes c) wire := by
  apply liveNodes_root c wire _ bound
  simp only [liveRoots,List.mem_append]
  exact Or.inl (Or.inl (List.mem_flatMap.mpr ⟨port,by simpa using portMember,by simpa using wireMember⟩))

theorem liveNodes_flop (c : Circuit) (flop : DFF) (member : flop ∈ c.flops)
    (wire : Nat) (root : wire ∈ [flop.q,flop.d,flop.clock] ++
      (match flop.asyncReset with | none => [] | some (reset,_,_) => [reset]))
    (bound : wire < c.nodes.size) : Live (liveNodes c) wire := by
  apply liveNodes_root c wire _ bound
  simp only [liveRoots,List.mem_append]
  exact Or.inl (Or.inr (List.mem_flatMap.mpr ⟨flop,by simpa using member,root⟩))

theorem liveNodes_initial (c : Circuit) (wire : Nat) (value : Bool)
    (member : (wire,value) ∈ c.initialValues) (bound : wire < c.nodes.size) :
    Live (liveNodes c) wire := by
  apply liveNodes_root c wire _ bound
  simp only [liveRoots,List.mem_append]
  exact Or.inr (List.mem_map.mpr ⟨(wire,value),by simpa using member,rfl⟩)

/-- The reference masked circuit keeps all leaf slots, including unused leaves. -/
theorem maskedNode_input (mask : Array Bool) (i : Nat) (name : String) (bit : Nat) :
    maskedNode mask i (.input name bit) = .input name bit := rfl

theorem maskedNode_state (mask : Array Bool) (i : Nat) (name : String) (bit : Nat) :
    maskedNode mask i (.state name bit) = .state name bit := rfl

theorem maskedNode_of_live (mask : Array Bool) (i : Nat) (node : Node) (live : Live mask i) :
    maskedNode mask i node = node := by
  have h : mask[i]?.getD false = true := live
  cases node <;> simp [maskedNode,h]

theorem maskedNodesFrom_length (mask : Array Bool) (offset : Nat) (nodes : List Node) :
    (maskedNodesFrom mask offset nodes).length = nodes.length := by
  induction nodes generalizing offset with
  | nil => rfl
  | cons node nodes ih => simp only [maskedNodesFrom,List.length_cons,ih]

theorem maskedCircuit_size (c : Circuit) (mask : Array Bool) :
    (maskedCircuit c mask).nodes.size = c.nodes.size := by
  simp [maskedCircuit,maskedNodesFrom_length]

def NodeClosed (mask : Array Bool) (i : Nat) : Node → Prop
  | .nand a b => Live mask i → Live mask a ∧ Live mask b
  | _ => True

def Remaining (mask : Array Bool) (offset : Nat) (nodes : List Node) : Prop :=
  ∀ i node, nodes[i]? = some node →
    NodeBelow (offset+i) node ∧ NodeClosed mask (offset+i) node

structure EvalAgree (mask : Array Bool) (offset : Nat) (left right : EvalState) : Prop where
  inputPos : right.1 = left.1
  statePos : right.2.1 = left.2.1
  leftSize : left.2.2.size = offset
  rightSize : right.2.2.size = offset
  values : ∀ i, i < offset → Live mask i → arrayValues right.2.2 i = arrayValues left.2.2 i

theorem arrayValues_push_at (values : Array Bool) (value : Bool) (offset : Nat)
    (size : values.size = offset) : arrayValues (values.push value) offset = value := by
  unfold arrayValues
  rw [← size,Array.getElem?_push_size]
  rfl

theorem evalStep_agree (inputs states : Array Bool) (mask : Array Bool) (offset : Nat)
    (left right : EvalState) (agree : EvalAgree mask offset left right)
    (node : Node) (below : NodeBelow offset node) (closed : NodeClosed mask offset node) :
    EvalAgree mask (offset+1) (evalStep inputs states left node)
      (evalStep inputs states right (maskedNode mask offset node)) := by
  constructor
  · cases flag : mask[offset]?.getD false <;> cases node <;>
      simp [maskedNode,flag,evalStep,agree.inputPos]
  · cases flag : mask[offset]?.getD false <;> cases node <;>
      simp [maskedNode,flag,evalStep,agree.statePos]
  · rw [evalStep_size,agree.leftSize]
  · rw [evalStep_size,agree.rightSize]
  · intro i bound live
    by_cases old : i < offset
    · rw [evalStep_keeps inputs states right _ i (by rw [agree.rightSize]; exact old),
        evalStep_keeps inputs states left _ i (by rw [agree.leftSize]; exact old)]
      exact agree.values i old live
    · have same : i = offset := by omega
      subst i
      rw [maskedNode_of_live mask offset node live]
      cases node with
      | const value =>
        simp only [evalStep]
        rw [arrayValues_push_at _ _ _ agree.rightSize,arrayValues_push_at _ _ _ agree.leftSize]
      | input name bit =>
        simp only [evalStep]
        rw [arrayValues_push_at _ _ _ agree.rightSize,arrayValues_push_at _ _ _ agree.leftSize,agree.inputPos]
      | state name bit =>
        simp only [evalStep]
        rw [arrayValues_push_at _ _ _ agree.rightSize,arrayValues_push_at _ _ _ agree.leftSize,agree.statePos]
      | nand a b =>
        have parents := closed live
        have ha := agree.values a below.1 parents.1
        have hb := agree.values b below.2 parents.2
        simp only [evalStep]
        rw [arrayValues_push_at _ _ _ agree.rightSize,arrayValues_push_at _ _ _ agree.leftSize]
        change (!(arrayValues right.2.2 a && arrayValues right.2.2 b)) =
          !(arrayValues left.2.2 a && arrayValues left.2.2 b)
        rw [ha,hb]

theorem remaining_head (mask : Array Bool) (offset : Nat) (node : Node) (nodes : List Node)
    (remaining : Remaining mask offset (node::nodes)) :
    NodeBelow offset node ∧ NodeClosed mask offset node := by
  simpa only [Nat.add_zero] using remaining 0 node (by simp)

theorem remaining_tail (mask : Array Bool) (offset : Nat) (node : Node) (nodes : List Node)
    (remaining : Remaining mask offset (node::nodes)) : Remaining mask (offset+1) nodes := by
  intro i actual lookup
  simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
    remaining (i+1) actual (by simpa using lookup)

theorem fold_masked_agree (inputs states : Array Bool) (mask : Array Bool)
    (nodes : List Node) (offset : Nat) (left right : EvalState)
    (agree : EvalAgree mask offset left right) (remaining : Remaining mask offset nodes) :
    EvalAgree mask (offset+nodes.length)
      (nodes.foldl (evalStep inputs states) left)
      ((maskedNodesFrom mask offset nodes).foldl (evalStep inputs states) right) := by
  induction nodes generalizing offset left right with
  | nil => simpa using agree
  | cons node nodes ih =>
    have head := remaining_head mask offset node nodes remaining
    have tail := remaining_tail mask offset node nodes remaining
    have next := evalStep_agree inputs states mask offset left right agree node head.1 head.2
    simpa [List.foldl_cons,maskedNodesFrom,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ih (offset+1) _ _ next tail

/-- Erasing dead combinational equations preserves production evaluation at
all live wire IDs, for every input/state array. Input/state cursor positions
are preserved even for unused leaves and interleaved node kinds. -/
theorem masked_evaluate_eq (c : Circuit) (mask : Array Bool)
    (topological : Topological c.nodes) (closed : Closed c.nodes mask)
    (inputs states : Array Bool) (wire : Nat) (bound : wire < c.nodes.size)
    (live : Live mask wire) :
    arrayValues (evaluate (maskedCircuit c mask) inputs states) wire =
      arrayValues (evaluate c inputs states) wire := by
  have initial : EvalAgree mask 0 ⟨0,0,#[]⟩ ⟨0,0,#[]⟩ := by
    constructor <;> try rfl
    intro i hi _
    omega
  have remaining : Remaining mask 0 c.nodes.toList := by
    intro i node lookup
    have hn : c.nodes[i]? = some node := by simpa using lookup
    cases node with
    | const => trivial
    | input => trivial
    | state => trivial
    | nand a b =>
      simp only [Nat.zero_add]
      change (a < i ∧ b < i) ∧ (Live mask i → Live mask a ∧ Live mask b)
      exact ⟨topological i a b hn,closed i a b hn⟩
  have result := fold_masked_agree inputs states mask c.nodes.toList 0 _ _ initial remaining
  simpa only [evaluate_eq_fold,maskedCircuit,Array.toArray_toList,Nat.zero_add,Array.length_toList]
    using result.values wire (by simpa using bound) live

/-- The mask is generated by the actual production liveness pass. -/
theorem liveNodes_evaluate_eq (c : Circuit) (topological : Topological c.nodes)
    (inputs states : Array Bool) (wire : Nat) (bound : wire < c.nodes.size)
    (live : Live (liveNodes c) wire) :
    arrayValues (evaluate (maskedCircuit c (liveNodes c)) inputs states) wire =
      arrayValues (evaluate c inputs states) wire :=
  masked_evaluate_eq c (liveNodes c) topological (liveNodes_closed c topological)
    inputs states wire bound live

theorem masked_busValue_eq (c : Circuit) (mask : Array Bool)
    (topological : Topological c.nodes) (closed : Closed c.nodes mask)
    (inputs states : Array Bool) (bus : Bus)
    (bounds : ∀ wire ∈ bus.bits, wire < c.nodes.size)
    (live : ∀ wire ∈ bus.bits, Live mask wire) :
    bus.value (arrayValues (evaluate (maskedCircuit c mask) inputs states)) =
      bus.value (arrayValues (evaluate c inputs states)) := by
  unfold Bus.value
  congr 2
  apply List.map_congr_left
  intro wire member
  have member' : wire ∈ bus.bits := by simpa using member
  exact masked_evaluate_eq c mask topological closed inputs states wire
    (bounds wire member') (live wire member')

theorem liveNodes_output_value (c : Circuit) (topological : Topological c.nodes)
    (inputs states : Array Bool) (port : Port) (member : port ∈ c.outputs)
    (bounds : ∀ wire ∈ port.bus.bits, wire < c.nodes.size) :
    port.bus.value (arrayValues (evaluate (maskedCircuit c (liveNodes c)) inputs states)) =
      port.bus.value (arrayValues (evaluate c inputs states)) := by
  apply masked_busValue_eq c (liveNodes c) topological (liveNodes_closed c topological)
    inputs states port.bus bounds
  intro wire hw
  exact liveNodes_output c port member wire hw (bounds wire hw)

/-- Named, sized and ordered output observations survive actual DCE. Repeated
wires and arbitrary bus bit order are preserved, rather than compared as sets. -/
theorem liveNodes_outputs (c : Circuit) (topological : Topological c.nodes)
    (inputs states : Array Bool)
    (bounds : ∀ port ∈ c.outputs, ∀ wire ∈ port.bus.bits, wire < c.nodes.size) :
    (c.outputs.toList.map (fun port => (port.name,port.bus.width,
      (port.bus.value (arrayValues (evaluate (maskedCircuit c (liveNodes c)) inputs states))).toNat))) =
    (c.outputs.toList.map (fun port => (port.name,port.bus.width,
      (port.bus.value (arrayValues (evaluate c inputs states))).toNat))) := by
  apply List.map_congr_left
  intro port member
  have hm : port ∈ c.outputs := by simpa using member
  rw [liveNodes_output_value c topological inputs states port hm (bounds port hm)]

theorem liveNodes_flop_value (c : Circuit) (topological : Topological c.nodes)
    (inputs states : Array Bool) (flop : DFF) (member : flop ∈ c.flops)
    (wire : Nat) (root : wire ∈ [flop.q,flop.d,flop.clock] ++
      (match flop.asyncReset with | none => [] | some (reset,_,_) => [reset]))
    (bound : wire < c.nodes.size) :
    arrayValues (evaluate (maskedCircuit c (liveNodes c)) inputs states) wire =
      arrayValues (evaluate c inputs states) wire :=
  liveNodes_evaluate_eq c topological inputs states wire bound
    (liveNodes_flop c flop member wire root bound)

theorem liveNodes_initial_value (c : Circuit) (topological : Topological c.nodes)
    (inputs states : Array Bool) (wire : Nat) (value : Bool)
    (member : (wire,value) ∈ c.initialValues) (bound : wire < c.nodes.size) :
    arrayValues (evaluate (maskedCircuit c (liveNodes c)) inputs states) wire =
      arrayValues (evaluate c inputs states) wire :=
  liveNodes_evaluate_eq c topological inputs states wire bound
    (liveNodes_initial c wire value member bound)

theorem partialRealizes_of_realizes (nodes : Array Node) (mask : Array Bool)
    (values : Wire → Bool) (all : Realizes nodes values) :
    PartialRealizes nodes mask values := fun i node hn _ => all i node hn

/-- Kept combinational equations have a unique value once their live leaves
agree. The theorem quantifies all leaf valuations and does not enumerate them. -/
theorem live_values_unique (nodes : Array Node) (mask : Array Bool)
    (topological : Topological nodes) (closed : Closed nodes mask)
    (left right : Wire → Bool)
    (hl : PartialRealizes nodes mask left) (hr : PartialRealizes nodes mask right)
    (leaves : LeavesAgree nodes mask left right)
    (i : Nat) (hi : i < nodes.size) (live : Live mask i) :
    left i = right i := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    cases hn : nodes[i]? with
    | none =>
      have bound := Array.getElem?_eq_none_iff.mp hn
      omega
    | some node =>
      cases node with
      | const value => exact (hl i _ hn live).trans (hr i _ hn live).symm
      | input name bit => exact leaves i _ hn live
      | state name bit => exact leaves i _ hn live
      | nand a b =>
        have ab := topological i a b hn
        have roots := closed i a b hn live
        have leftEq := hl i _ hn live
        have rightEq := hr i _ hn live
        change left i = !(left a && left b) at leftEq
        change right i = !(right a && right b) at rightEq
        rw [leftEq,rightEq,ih a ab.1 (by omega) roots.1,ih b ab.2 (by omega) roots.2]

/-- Any partial realization with matching live leaf values agrees with the
actual production linear evaluator at every kept node. -/
theorem live_evaluate_eq (c : Circuit) (mask : Array Bool)
    (topological : Topological c.nodes) (closed : Closed c.nodes mask)
    (inputs states : Array Bool) (values : Wire → Bool)
    (realizes : PartialRealizes c.nodes mask values)
    (leaves : LeavesAgree c.nodes mask values (arrayValues (evaluate c inputs states)))
    (i : Nat) (hi : i < c.nodes.size) (live : Live mask i) :
    values i = arrayValues (evaluate c inputs states) i :=
  live_values_unique c.nodes mask topological closed values _ realizes
    (partialRealizes_of_realizes c.nodes mask _ (evaluate_realizes c inputs states topological))
    leaves i hi live

end LeanEDA.DeadCode
