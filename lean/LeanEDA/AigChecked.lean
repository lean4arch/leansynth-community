import LeanEDA.Aig
import LeanEDA.AigCertificate

/-! The public optimization path always runs the independent admission gate. -/
namespace LeanEDA.AigChecked

structure Result (source : Backend.Circuit) where
  proposal : Aig.Proposal
  certificate : AigCertificate.Certified source

def optimize (source : Backend.Circuit) (options : Aig.Options := {}) :
    Except String (Result source) := do
  let proposal ← Aig.optimize source options
  let certificate ← AigCertificate.certify source proposal options.workLimit
  return ⟨proposal,certificate⟩

def Result.circuit {source : Backend.Circuit} (result : Result source) : Backend.Circuit :=
  result.certificate.circuit

def Result.statistics {source : Backend.Circuit} (result : Result source) : Lean.Json :=
  let s := result.proposal.statistics
  Lean.Json.mkObj [
    ("aig_optimization",Lean.toJson true),
    ("aig_model",Lean.toJson "complemented-edge-and-inverter-graph"),
    ("aig_source_nands",Lean.toJson s.sourceNands),
    ("aig_and_nodes",Lean.toJson s.andNodes),
    ("aig_live_and_nodes",Lean.toJson s.liveAndNodes),
    ("aig_structural_hits",Lean.toJson s.structuralHits),
    ("aig_constant_folds",Lean.toJson s.constantFolds),
    ("aig_idempotent_folds",Lean.toJson s.idempotentFolds),
    ("aig_complement_folds",Lean.toJson s.complementFolds),
    ("aig_absorption_rewrites",Lean.toJson s.absorptionRewrites),
    ("aig_balance_changes",Lean.toJson s.balanceChanges),
    ("aig_work",Lean.toJson s.work),
    ("aig_certificate_work",Lean.toJson result.certificate.work),
    ("aig_semantic_check",Lean.toJson "all-source-equations-and-positional-leaves"),
    ("aig_metadata_check",Lean.toJson "reconstructed-interface-dff-reset-initialization")]

end LeanEDA.AigChecked
