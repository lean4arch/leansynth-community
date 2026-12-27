import LeanEDA.NetlistReadback

/-! Actual emission with an independent readback gate. The returned evidence
binds the concrete text to the parsed live circuit projection. It does not
assert full IEEE text semantics or source-frontend correctness. -/
namespace LeanEDA.CheckedEmission
open Backend

structure Artifact (circuit : Circuit) where
  text : String
  certificate : NetlistReadback.Certified circuit text

def emit (circuit : Circuit) : Except String (Artifact circuit) :=
  let text := Backend.verilog circuit
  match NetlistReadback.certify circuit text with
  | .error message => .error message
  | .ok certificate => .ok ⟨text,certificate⟩

theorem emit_text {circuit : Circuit} {artifact : Artifact circuit}
    (run : emit circuit = .ok artifact) : artifact.text = Backend.verilog circuit := by
  dsimp only [emit] at run
  split at run
  · cases run
  · cases run
    rfl

theorem parsed (circuit : Circuit) (artifact : Artifact circuit) :
    NetlistReadback.parse artifact.text = .ok artifact.certificate.document :=
  artifact.certificate.parsed

theorem projection (circuit : Circuit) (artifact : Artifact circuit) :
    artifact.certificate.document = NetlistReadback.project circuit :=
  artifact.certificate.exact

end LeanEDA.CheckedEmission
