import LeanEDA.AigTypes
import LeanEDA.AigLeaves
import LeanEDA.Lut6Certificate
import LeanEDA.NetlistReadbackProofs

/-! Translation validation of the untrusted AIG optimizer. Every old NAND
equation is recomputed over an independently interpreted, at-most-six-wire
target cut. The checker also checks positional input/state correspondence and
reconstructs all interface, DFF, reset, and initialization metadata. -/
namespace LeanEDA.AigCertificate
open Backend DagProofs Lut6Tables Aig

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

def LeafReads (source target : Backend.Circuit) (image : Array Wire) (wire : Wire) : Prop :=
  ∀ inputs states, arrayValues (Backend.evaluate target inputs states) (imageAt image wire) =
    arrayValues (Backend.evaluate source inputs states) wire

structure CheckedLeaf (source target : Backend.Circuit) (image : Array Wire) (wire : Wire) : Type where
  correct : LeafReads source target image wire

def certifyLeaf (source target : Backend.Circuit) (image : Array Wire)
    (sourceSlots targetSlots : Array AigLeaves.Slot)
    (sourceEq : sourceSlots = AigLeaves.slots source.nodes)
    (targetEq : targetSlots = AigLeaves.slots target.nodes) (wire : Wire) :
    Except String (CheckedLeaf source target image wire) :=
  match src : sourceSlots[wire]? with
  | some (.input index) =>
    if dst : targetSlots[imageAt image wire]? = some (.input index) then
      .ok ⟨by
        intro inputs states
        have s := AigLeaves.slots_correct source inputs states wire (.input index)
          (inputs[index]?.getD false) (by simpa only [sourceEq] using src) rfl
        have t := AigLeaves.slots_correct target inputs states (imageAt image wire) (.input index)
          (inputs[index]?.getD false) (by simpa only [targetEq] using dst) rfl
        exact t.trans s.symm⟩
    else .error "aig certificate: primary-input cursor changed"
  | some (.state index) =>
    if dst : targetSlots[imageAt image wire]? = some (.state index) then
      .ok ⟨by
        intro inputs states
        have s := AigLeaves.slots_correct source inputs states wire (.state index)
          (states[index]?.getD false) (by simpa only [sourceEq] using src) rfl
        have t := AigLeaves.slots_correct target inputs states (imageAt image wire) (.state index)
          (states[index]?.getD false) (by simpa only [targetEq] using dst) rfl
        exact t.trans s.symm⟩
    else .error "aig certificate: state cursor changed"
  | _ => .error "aig certificate: expected a positional leaf"

structure CheckedNand (nodes : Array Backend.Node) (out left right : Wire) : Type where
  correct : ∀ values, DagProofs.Realizes nodes values →
    values out = !(values left && values right)

def certifyNand (nodes : Array Backend.Node) (pins : List Wire)
    (out left right : Wire) (fuel : Nat) :
    Except String (CheckedNand nodes out left right × Nat) := do
  if width : pins.length ≤ 6 then
    let (remaining,trace) ← Lut6Certificate.discover nodes pins fuel
      [(left,false),(right,false),(out,false)] {} []
    match checked : computeTrace nodes pins trace {} with
    | none => throw "aig certificate: invalid target-cone order"
    | some cache =>
      match a : cache[left]?, b : cache[right]?, o : cache[out]? with
      | some ta, some tb, some tout =>
        if equation : tout = ~~~(ta &&& tb) then
          let correct := computeTrace_correct nodes pins width trace {} cache
            (cache_empty nodes pins) checked
          return (⟨by
            intro values realizes
            rw [← correct out tout o values realizes,equation,
              nandTable_bit _ _ _ (address_bound pins width values),
              correct left ta a values realizes,correct right tb b values realizes]⟩,remaining)
        else throw "aig certificate: rewritten NAND equation is false"
      | _,_,_ => throw "aig certificate: target cone has no checked root"
  else throw "aig certificate: more than six boundary wires"

def NodeCorrect (source target : Backend.Circuit) (image : Array Wire)
    (wire : Wire) (node : Backend.Node) : Prop :=
  (∀ values, DagProofs.Realizes target.nodes values →
    NodeHolds (fun original => values (imageAt image original)) wire node) ∧
  match node with
  | .input .. | .state .. => LeafReads source target image wire
  | _ => True

structure CheckedNode (source target : Backend.Circuit) (image : Array Wire)
    (wire : Wire) (node : Backend.Node) : Type where
  correct : NodeCorrect source target image wire node

def certifyNode (source target : Backend.Circuit) (image : Array Wire)
    (cuts : Array (List Wire)) (sourceSlots targetSlots : Array AigLeaves.Slot)
    (sourceEq : sourceSlots = AigLeaves.slots source.nodes)
    (targetEq : targetSlots = AigLeaves.slots target.nodes)
    (wire : Wire) (node : Backend.Node) (fuel : Nat) :
    Except String (CheckedNode source target image wire node × Nat) := do
  match node with
  | .const value =>
    let (cert,remaining) ← Lut6Certificate.certifyCell target.nodes
      ⟨imageAt image wire,#[],Lut6.constantTable value⟩ fuel
    return (⟨⟨by
      intro values realizes
      have result := cert.correct values realizes
      exact result.symm.trans (constantTable_bit value _ (address_bound [] (by decide) values)), trivial⟩⟩,remaining)
  | .input _ _ | .state _ _ =>
    let cert ← certifyLeaf source target image sourceSlots targetSlots sourceEq targetEq wire
    return (⟨⟨by intro _ _; trivial,cert.correct⟩⟩,fuel)
  | .nand left right =>
    let (cert,remaining) ← certifyNand target.nodes (cuts[wire]?.getD [])
      (imageAt image wire) (imageAt image left) (imageAt image right) fuel
    return (⟨⟨cert.correct,trivial⟩⟩,remaining)

structure CheckedNodes (source target : Backend.Circuit) (image : Array Wire)
    (goal : List (Backend.Node × Nat)) : Type where
  complete : ∀ entry ∈ goal, NodeCorrect source target image entry.2 entry.1

/-- A proof accumulator keeps the executable traversal in tail position. -/
def certifyNodesLoop (source target : Backend.Circuit) (image : Array Wire)
    (cuts : Array (List Wire)) (sourceSlots targetSlots : Array AigLeaves.Slot)
    (sourceEq : sourceSlots = AigLeaves.slots source.nodes)
    (targetEq : targetSlots = AigLeaves.slots target.nodes)
    (goal : List (Backend.Node × Nat)) :
    (todo : List (Backend.Node × Nat)) →
    (∀ entry ∈ goal, entry ∉ todo → NodeCorrect source target image entry.2 entry.1) →
    Nat → Except String (CheckedNodes source target image goal × Nat)
  | [], prior, fuel => .ok (⟨by intro entry member; exact prior entry member (by simp)⟩,fuel)
  | _ :: _, _, 0 => .error "aig certificate: work budget exceeded"
  | entry :: rest, prior, fuel+1 =>
    match certifyNode source target image cuts sourceSlots targetSlots
        sourceEq targetEq entry.2 entry.1 fuel with
    | .error message => .error s!"aig certificate: source wire {entry.2}: {message}"
    | .ok (cert,remaining) =>
      certifyNodesLoop source target image cuts sourceSlots targetSlots sourceEq targetEq goal rest
        (by
          intro actual member absent
          by_cases same : actual = entry
          · subst actual; exact cert.correct
          · exact prior actual member (by simpa only [List.mem_cons,not_or,same,false_or] using absent))
        remaining

structure Certified (source : Backend.Circuit) where
  circuit : Backend.Circuit
  image : Array Wire
  shape : circuit = rewire source circuit.nodes image
  sourceOrdered : Topological source.nodes
  targetOrdered : Topological circuit.nodes
  rootsBound : ∀ wire ∈ Backend.liveRoots source, wire < source.nodes.size
  equations : ∀ values, DagProofs.Realizes circuit.nodes values →
    DagProofs.Realizes source.nodes (fun wire => values (imageAt image wire))
  leaves : ∀ (wire : Wire) (node : Backend.Node), source.nodes[wire]? = some node →
    (match node with | .input .. | .state .. => LeafReads source circuit image wire | _ => True)
  work : Nat

def leafIdentities (nodes : Array Backend.Node) : List (Bool × String × Nat) :=
  nodes.toList.filterMap fun node => match node with
    | .input name bit => some (false,name,bit)
    | .state name bit => some (true,name,bit)
    | _ => none

/-- Reconstruct metadata, then admit only independently checked equations and
positional leaves. An invalid proposal cannot produce a `Certified` result. -/
def certify (source : Backend.Circuit) (proposal : Proposal) (workLimit : Nat := 20000000) :
    Except String (Certified source) := do
  Backend.check source
  let target := rewire source proposal.circuit.nodes proposal.image
  Backend.check target
  if leafIdentities source.nodes != leafIdentities target.nodes then
    throw "aig certificate: leaf identity/order/count changed"
  if proposal.image.size != source.nodes.size || proposal.cuts.size != source.nodes.size then
    throw "aig certificate: image/cut size does not match source"
  if !(proposal.image.all (· < target.nodes.size)) then
    throw "aig certificate: out-of-range image"
  if sourceTopo : NetlistReadback.topologyOK source.nodes = true then
    if targetTopo : NetlistReadback.topologyOK target.nodes = true then
      if roots : ∀ wire ∈ Backend.liveRoots source, wire < source.nodes.size then
        let entries := source.nodes.toList.zipIdx
        let (batch,remaining) ← certifyNodesLoop source target proposal.image proposal.cuts
          (AigLeaves.slots source.nodes) (AigLeaves.slots target.nodes) rfl rfl entries entries
          (by intro _ member absent; exact False.elim (absent member)) workLimit
        return {
          circuit := target,image := proposal.image,shape := rfl,
          sourceOrdered := NetlistReadback.topologyOK_sound sourceTopo,
          targetOrdered := NetlistReadback.topologyOK_sound targetTopo,
          rootsBound := roots,
          equations := by
            intro values realizes wire node lookup
            have member : (node,wire) ∈ entries := by
              simpa only [entries,List.mk_mem_zipIdx_iff_getElem?,Array.getElem?_toList] using lookup
            exact (batch.complete _ member).1 values realizes,
          leaves := by
            intro wire node lookup
            have member : (node,wire) ∈ entries := by
              simpa only [entries,List.mk_mem_zipIdx_iff_getElem?,Array.getElem?_toList] using lookup
            exact (batch.complete _ member).2,
          work := workLimit-remaining }
      else throw "aig certificate: out-of-range observable source root"
    else throw "aig certificate: non-topological target"
  else throw "aig certificate: non-topological source"

theorem Certified.evaluate_eq {source : Backend.Circuit} (cert : Certified source)
    (inputs states : Array Bool) (wire : Wire) (bound : wire < source.nodes.size) :
    arrayValues (Backend.evaluate cert.circuit inputs states) (imageAt cert.image wire) =
      arrayValues (Backend.evaluate source inputs states) wire := by
  let left := fun i => arrayValues (Backend.evaluate cert.circuit inputs states) (imageAt cert.image i)
  let right := arrayValues (Backend.evaluate source inputs states)
  have hl := cert.equations _ (evaluate_realizes _ inputs states cert.targetOrdered)
  have hr := evaluate_realizes source inputs states cert.sourceOrdered
  change left wire = right wire
  revert bound
  induction wire using Nat.strongRecOn with
  | ind wire ih =>
    intro bound
    cases lookup : source.nodes[wire]? with
    | none =>
      have outside := Array.getElem?_eq_none_iff.mp lookup
      exact False.elim (Nat.not_lt_of_ge outside bound)
    | some node =>
      cases node with
      | const value => exact (hl wire _ lookup).trans (hr wire _ lookup).symm
      | input name bit => exact cert.leaves wire _ lookup inputs states
      | state name bit => exact cert.leaves wire _ lookup inputs states
      | nand a b =>
        have parents := cert.sourceOrdered wire a b lookup
        have le := hl wire _ lookup
        have re := hr wire _ lookup
        change left wire = !(left a && left b) at le
        change right wire = !(right a && right b) at re
        rw [le,re,ih a parents.1 (Nat.lt_trans parents.1 bound),
          ih b parents.2 (Nat.lt_trans parents.2 bound)]

end LeanEDA.AigCertificate
