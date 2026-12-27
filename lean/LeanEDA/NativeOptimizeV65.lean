import LeanEDA.NativeTimingV65
import LeanEDA.PrefixRecoveryV43
import LeanEDA.AigChecked

/-! Proof-carrying arithmetic alternatives for the independent native flow.
Prefix recovery operates on the actual original NAND graph. Each admitted
alternative retains its typed prefix/AIG checks, is mapped to physical cells,
and is evaluated at every supplied Liberty corner before deterministic
selection. Failed optional alternatives never replace a usable baseline. -/
namespace LeanEDA.NativeOptimizeV65
open Backend NativeLibertyV65 NativeMappingV65 NativeTimingV65

structure Options where
  aig : Bool := true
  «prefix» : Bool := true
  aigWorkLimit : Nat := 20000000
  recovery : PrefixRecoveryV43.Options := {
    families := #[.brentKung,.koggeStone]
    useXorPropagate := true
    recovery := {
      liveOnly := true,nodeLimit := 1000000,workLimit := 20000000,seedLimit := 8192}
    certificateWork := 20000000
    fanoutWork := 2000000 }
  deriving Inhabited

/-- The pre-AIG circuit is computed from the retained typed source relation. -/
def candidateInput (original : Backend.Circuit)
    (proposal : Option (PrefixRecoveryV43.Candidate original)) : Backend.Circuit :=
  match proposal with
  | none => original
  | some p => p.certificate.circuit

/-- Both optimization admission objects remain available in the returned
result. JSON fields are reporting metadata and are never proof inputs. -/
structure CheckedSource where
  original : Backend.Circuit
  prefixCandidate : Option (PrefixRecoveryV43.Candidate original)
  aigResult : Option (AigChecked.Result (candidateInput original prefixCandidate))
  aigError : Option String := none

def CheckedSource.reference (checked : CheckedSource) : Backend.Circuit :=
  match checked.aigResult with
  | some result => result.circuit
  | none => candidateInput checked.original checked.prefixCandidate

def CheckedSource.evidence (checked : CheckedSource) : Lean.Json :=
  Lean.Json.mkObj [
    ("prefix_typed_certificate",Lean.toJson checked.prefixCandidate.isSome),
    ("prefix",match checked.prefixCandidate with
      | none => Lean.Json.null
      | some candidate => candidate.json),
    ("prefix_proof_type",Lean.toJson "RewriteCertificate.Certified original; actual original NAND image and complete fanout propagation"),
    ("aig_typed_certificate",Lean.toJson checked.aigResult.isSome),
    ("aig",match checked.aigResult with
      | none => Lean.Json.null
      | some result => result.statistics),
    ("aig_error",Lean.toJson checked.aigError),
    ("mapping_proof_edge",Lean.toJson "selected reference DAG to actual physical-cell cut cover"),
    ("proof_composition",Lean.toJson "original NAND -> optional typed prefix certificate -> optional typed AIG certificate -> source-bound native mapping certificate")]

structure Metrics where
  area : Float
  cells : Nat
  worstSetupSlackNs : Float
  worstHoldSlackNs : Option Float
  electricalViolations : Nat
  feasible : Bool
  deriving Inhabited, Repr

structure Selection where
  reference : Backend.Circuit
  mapping : NativeMappingV65.Result
  timings : Array NativeTimingV65.Report
  label : String
  evidence : Lean.Json
  checks : CheckedSource
  metrics : Metrics

structure Result where
  selected : Selection
  candidates : Lean.Json
  prefixStats : Lean.Json

private def metrics (mapping : NativeMappingV65.Result)
    (timings : Array NativeTimingV65.Report) : Metrics := Id.run do
  let mut setup := (timings[0]?.map (·.worstSetupSlackNs)).getD 0.0
  let mut hold : Option Float := none
  let mut electrical := 0
  let mut feasible := !timings.isEmpty
  for report in timings do
    setup := min setup report.worstSetupSlackNs
    if let some slack := report.worstHoldSlackNs then
      hold := some (min (hold.getD slack) slack)
      if slack < 0 then feasible := false
    electrical := electrical + report.capacitanceViolations + report.slewViolations
    if report.worstSetupSlackNs < 0 || report.capacitanceViolations != 0 || report.slewViolations != 0 then
      feasible := false
  return {
    area := mapping.area,cells := mapping.circuit.comb.size+mapping.circuit.flops.size
    worstSetupSlackNs := setup,worstHoldSlackNs := hold,electricalViolations := electrical,feasible }

/-- Stable ties retain the incumbent. Feasibility is evaluated over every
supplied corner; absence of sequential hold endpoints is not a hold failure. -/
def better (objective : String) (candidate incumbent : Metrics) : Bool :=
  if candidate.feasible != incumbent.feasible then candidate.feasible
  else if !candidate.feasible then
    candidate.worstSetupSlackNs > incumbent.worstSetupSlackNs ||
      (candidate.worstSetupSlackNs == incumbent.worstSetupSlackNs && candidate.area < incumbent.area)
  else if objective == "timing" then
    candidate.worstSetupSlackNs > incumbent.worstSetupSlackNs ||
      (candidate.worstSetupSlackNs == incumbent.worstSetupSlackNs && candidate.area < incumbent.area)
  else
    candidate.area < incumbent.area ||
      (candidate.area == incumbent.area && candidate.worstSetupSlackNs > incumbent.worstSetupSlackNs)

private def cornerJson (report : NativeTimingV65.Report) : Lean.Json := Lean.Json.mkObj [
  ("library",Lean.toJson report.library),
  ("setup_slack_ns",floatJson report.worstSetupSlackNs),
  ("hold_slack_ns",match report.worstHoldSlackNs with | none => Lean.Json.null | some s => floatJson s),
  ("capacitance_violations",Lean.toJson report.capacitanceViolations),
  ("slew_violations",Lean.toJson report.slewViolations),
  ("out_of_table_domain_evaluations",Lean.toJson report.tableDomainExtrapolations)]

def Selection.toJson (selected : Selection) : Lean.Json := Lean.Json.mkObj [
  ("label",Lean.toJson selected.label),("status",Lean.toJson "completed"),
  ("area",floatJson selected.metrics.area),("cells",Lean.toJson selected.metrics.cells),
  ("combinational_cells",Lean.toJson selected.mapping.circuit.comb.size),
  ("flops",Lean.toJson selected.mapping.circuit.flops.size),
  ("worst_setup_slack_ns",floatJson selected.metrics.worstSetupSlackNs),
  ("worst_hold_slack_ns",match selected.metrics.worstHoldSlackNs with | none => Lean.Json.null | some s => floatJson s),
  ("electrical_violations",Lean.toJson selected.metrics.electricalViolations),
  ("all_corner_feasible",Lean.toJson selected.metrics.feasible),
  ("corners",Lean.Json.arr (selected.timings.map cornerJson)),
  ("evidence",selected.evidence)]

private def prepare (original : Backend.Circuit)
    (proposal : Option (PrefixRecoveryV43.Candidate original)) (options : Options) : CheckedSource :=
  let input := candidateInput original proposal
  if options.aig then
    match AigChecked.optimize input {workLimit := options.aigWorkLimit} with
    | .ok result => ⟨original,proposal,some result,none⟩
    | .error message => ⟨original,proposal,none,some message⟩
  else ⟨original,proposal,none,none⟩

private def evaluate (checks : CheckedSource) (label : String) (libraries : Array Library)
    (constraints : Constraints) (mapOptions : NativeMappingV65.Options) : Except String Selection := do
  let some mappingLibrary := libraries[0]? | throw "native optimization: no Liberty library"
  let reference := checks.reference
  let mapped ← match NativeMappingV65.map mappingLibrary reference mapOptions with
    | .ok value => pure value
    | .error message => throw ("mapping: "++message)
  NativeMappingV65.checkOriginal reference mapped.circuit
  let mut timings := #[]
  for library in libraries do
    match NativeTimingV65.analyze mappingLibrary library mapped.circuit constraints with
    | .ok report =>
      if report.worstSetupSlackNs.isNaN || report.worstSetupSlackNs.isInf ||
          report.worstHoldSlackNs.any (fun s => s.isNaN || s.isInf) then
        throw s!"timing corner {library.name}: non-finite endpoint slack"
      timings := timings.push report
    | .error message => throw s!"timing corner {library.name}: {message}"
  let metrics := metrics mapped timings
  return {
    reference,mapping := mapped,timings,label,evidence := checks.evidence,checks,metrics }

private def failure (label phase message : String) (evidence : Lean.Json := Lean.Json.null) : Lean.Json :=
  Lean.Json.mkObj [("label",Lean.toJson label),("status",Lean.toJson "failed"),
    ("phase",Lean.toJson phase),("message",Lean.toJson message),("evidence",evidence)]

/-- Compare the original implementation and two proof-carrying prefix families
using actual native mapping and all-corner NLDM analysis. Optional optimization
errors are recorded and preserve every previously completed implementation. -/
def run (original : Backend.Circuit) (libraries : Array Library)
    (constraints : Constraints) (mapOptions : NativeMappingV65.Options)
    (options : Options := {}) : Except String Result := do
  if libraries.isEmpty then throw "native optimization: at least one Liberty corner is required"
  if mapOptions.objective != "area" && mapOptions.objective != "timing" then
    throw "native optimization: objective must be area or timing"
  Backend.check original
  let mapOptions := {mapOptions with
    inputSlewNs := constraints.inputSlewNs,outputLoadPf := constraints.outputLoadPf}
  let mut selected : Option Selection := none
  let mut records : Array Lean.Json := #[]
  let baselineChecks := prepare original none options
  let baselineLabel := if baselineChecks.aigResult.isSome then "baseline+aig" else "baseline"
  match evaluate baselineChecks baselineLabel libraries constraints mapOptions with
  | .ok baseline =>
    selected := some baseline
    records := records.push baseline.toJson
  | .error message => records := records.push (failure baselineLabel "map-and-time" message baselineChecks.evidence)
  let mut prefixStats := Lean.Json.mkObj [("enabled",Lean.toJson false)]
  if options.prefix then
    let recovery := {options.recovery with families := #[.brentKung,.koggeStone]}
    match PrefixRecoveryV43.candidates original recovery with
    | .error message =>
      prefixStats := Lean.Json.mkObj [("enabled",Lean.toJson true),("error",Lean.toJson message)]
      records := records.push (failure "prefix-recovery" "recovery" message)
    | .ok (proposals,stats) =>
      prefixStats := stats.json.mergeObj (Lean.Json.mkObj [("enabled",Lean.toJson true)])
      for refusal in stats.refusals do
        records := records.push (failure "prefix-proposal" "construction-or-certificate" refusal)
      for proposal in proposals do
        let checks := prepare original (some proposal) options
        let label := proposal.family.name ++ if checks.aigResult.isSome then "+aig" else ""
        match evaluate checks label libraries constraints mapOptions with
        | .error message => records := records.push (failure label "map-and-time" message checks.evidence)
        | .ok candidate =>
          records := records.push candidate.toJson
          match selected with
          | none => selected := some candidate
          | some incumbent =>
            if better mapOptions.objective candidate.metrics incumbent.metrics then selected := some candidate
  let some chosen := selected |
    throw ("native optimization: no usable implementation; " ++ (Lean.Json.arr records).compress)
  return {
    selected := chosen,candidates := Lean.Json.arr records,prefixStats }

end LeanEDA.NativeOptimizeV65
