import LeanEDA.CheckedEmission
import LeanEDA.JsonStreamV41

/-!
Checked Boolean candidates for an external, technology-aware ASIC backend.
The exported Verilog is the same independently read-back-checked subset as the
ordinary NAND backend.  No NAND count or depth is used as an ASIC cost estimate.
Liberty mapping, STA and external equivalence are separate admission steps.
-/
namespace LeanEDA.AsicExportV58
open Backend

private def wirePrefix (c : Circuit) : String := Id.run do
  let names := if c.portOrder.isEmpty then
    (c.inputs ++ c.outputs).toList.map (·.name) else c.portOrder.toList
  let mut wireBase := "__leaneda_w"
  for _ in [0:((names.map String.length).foldl max 0)+1] do
    if names.any (fun name => name.startsWith wireBase) then wireBase := wireBase ++ "_"
  return wireBase

private def wireJson (c : Circuit) (wire : Nat) : Lean.Json :=
  match c.nodes[wire]? with
  | some (.input name bit) => Lean.Json.mkObj [
      ("kind",Lean.toJson "input"),("name",Lean.toJson name),("bit",Lean.toJson bit)]
  | some (.state name bit) => Lean.Json.mkObj [
      ("kind",Lean.toJson "state"),("name",Lean.toJson name),("bit",Lean.toJson bit)]
  | _ => Lean.Json.mkObj [("kind",Lean.toJson "internal"),("wire",Lean.toJson wire)]

def stateManifest (c : Circuit) : Lean.Json :=
  let wireBase := wirePrefix c
  Lean.Json.mkObj [
    ("schema",Lean.toJson "leaneda.asic-state.v58"),
    ("top",Lean.toJson c.name),
    ("inputs",Lean.Json.arr (c.inputs.map fun p => Lean.Json.mkObj [
      ("name",Lean.toJson p.name),("width",Lean.toJson p.bus.width)])),
    ("outputs",Lean.Json.arr (c.outputs.map fun p => Lean.Json.mkObj [
      ("name",Lean.toJson p.name),("width",Lean.toJson p.bus.width)])),
    ("initial_values_present",Lean.toJson (!c.initialValues.isEmpty)),
    ("states",Lean.Json.arr (c.flops.map fun f =>
      (wireJson c f.q).mergeObj (Lean.Json.mkObj [
        ("emitted_wire",Lean.toJson s!"{wireBase}{f.q}"),
        ("q_wire",Lean.toJson f.q),("d_wire",Lean.toJson f.d),
        ("clock",wireJson c f.clock),
        ("async_reset",match f.asyncReset with
          | none => Lean.Json.null
          | some (wire,high,value) => (wireJson c wire).mergeObj (Lean.Json.mkObj [
              ("active_high",Lean.toJson high),("value",Lean.toJson value)]))])))]

/-- An existing nonempty directory is never silently overwritten. -/
def prepareDirectory (directory : System.FilePath) : IO Unit := do
  if ← directory.pathExists then
    unless ← directory.isDir do throw (IO.userError "ASIC candidate destination is not a directory")
    unless (← directory.readDir).isEmpty do
      throw (IO.userError "ASIC candidate directory must be empty; use a fresh destination")
  else IO.FS.createDirAll directory

def emit (directory : System.FilePath) (index : Nat) (label origin : String)
    (circuit : Circuit) (evidence : Lean.Json) : IO Lean.Json := do
  let artifact ← match CheckedEmission.emit circuit with
    | .ok value => pure value
    | .error message => throw (IO.userError s!"ASIC candidate readback: {message}")
  let file := s!"candidate_{index}.v"
  let stateFile := s!"candidate_{index}.state.json"
  IO.FS.writeFile (directory / file) artifact.text
  JsonStreamV41.writeFile (directory / stateFile) (stateManifest circuit)
  return Lean.Json.mkObj [
    ("id",Lean.toJson s!"c{index}"),("label",Lean.toJson label),
    ("origin",Lean.toJson origin),("file",Lean.toJson file),
    ("state_manifest",Lean.toJson stateFile),
    ("checked_emission",Lean.toJson true),
    ("boolean_statistics",Backend.statistics circuit),
    ("arithmetic_evidence",evidence)]

def finish (directory : System.FilePath) (top : String)
    (records : Array Lean.Json) (generation : Lean.Json) : IO Unit := do
  JsonStreamV41.writeFile (directory / "manifest.json") (Lean.Json.mkObj [
    ("schema",Lean.toJson "leaneda.asic-candidates.v58"),
    ("top",Lean.toJson top),("candidates",Lean.Json.arr records),
    ("generation",generation),
    ("selection",Lean.toJson "all emitted candidates; no Boolean-cost preselection"),
    ("trust_boundary",Lean.toJson "proved internal arithmetic and checked emission; external Liberty mapping, RTL equivalence and STA must be checked separately")])

end LeanEDA.AsicExportV58
