import LeanEDA.Synth
import LeanEDA.Preprocess
import LeanEDA.SourceCasePolicyV62
import LeanEDA.AigChecked
import LeanEDA.AsicExportV58
import LeanEDA.NativeTimingV65
import LeanEDA.NativeOptimizeV66
import LeanEDA.RunProfile

open LeanEDA
open LeanEDA.NativeLibertyV65 LeanEDA.NativeMappingV65 LeanEDA.NativeTimingV65

private def usage : String :=
  "LeanSynth V76 — native Lean RTL to Liberty standard cells\n" ++
  "  leaneda_native_v76 native-asic INPUT.sv [MORE.sv ...] --top TOP --out-dir DIR\n" ++
  "    (--nand-only | --liberty MAP.lib [--liberty CORNER.lib ...]) [--clock-period-ns 20]\n" ++
  "    [--area-recovery] [--objective area|timing] [--cut-limit 12] [--max-cut-inputs 4]\n" ++
  "    [--input-delay-ns 2] [--input-min-delay-ns 0] [--output-delay-ns 2]\n" ++
  "    [--input-slew-ns 0.1] [--clock-slew-ns 0.1] [--output-load-pf 0.02]\n" ++
  "    [--uncertainty-ns 0.2] [--hold-uncertainty-ns 0.05]\n" ++
  "    [--no-physical] [--no-buffer] [--no-size] [--no-clone] [--full-sta] [--audit-incremental]\n" ++
  "    [--param NAME=N] [-DNAME=VALUE] [-I DIR] [--undef-zero] [--no-aig] [--no-prefix]\n" ++
  "Use --nand-only to emit a checked reference_nand.v without mapping or timing.\n" ++
  "For native mapping, supply one or more compatible Liberty libraries in corner order.\n" ++
  "Output: mapped.v, reference_nand.v, state_manifest.json, constraints.sdc,\n" ++
  "        report.json, profile.json, timing_0.json [...].\n" ++
  "Synthesis, mapping, certificate admission, output readback and NLDM timing run in Lean.\n"

private structure NativeOptions where
  sources : Array System.FilePath := #[]
  top : String := ""
  directory : System.FilePath := "native_run"
  libraries : Array System.FilePath := #[]
  nandOnly : Bool := false
  parameters : Array (String × Nat) := #[]
  defines : Array (String × String) := #[]
  includes : Array System.FilePath := #[]
  undefZero : Bool := false
  aig : Bool := true
  prefixEnabled : Bool := true
  physical : NativeRepairV66.Options := {}
  auditIncremental : Bool := false
  remainderMode : String := "narrow"
  mapping : NativeMappingV65.Options := {}
  constraints : NativeTimingV65.Constraints := {}

private def natural (s : String) : Except String Nat :=
  match s.toNat? with | some n => .ok n | none => .error s!"expected a nonnegative integer, got '{s}'"

private def binding (s : String) : Except String (String × String) := do
  match s.splitOn "=" with
  | [key,value] =>
    if key.isEmpty then throw "empty parameter/macro name"
    return (key,value)
  | _ => throw s!"expected NAME=VALUE, got '{s}'"

private def parse : List String → NativeOptions → Except String NativeOptions
  | [], options => do
    if options.sources.isEmpty then throw "provide at least one RTL source file"
    if options.top.isEmpty then throw "--top TOP is required"
    if options.nandOnly && !options.libraries.isEmpty then
      throw "--nand-only and --liberty cannot be used together"
    if !options.nandOnly && options.libraries.isEmpty then
      throw "specify --liberty FILE for mapping or --nand-only for frontend output"
    return options
  | "native-asic"::rest,options => parse rest options
  | "--nand-only"::rest,options => parse rest {options with nandOnly := true}
  | "--top"::value::rest,options => parse rest {options with top := value}
  | "--out-dir"::value::rest,options => parse rest {options with directory := value}
  | "--liberty"::value::rest,options => parse rest {options with libraries := options.libraries.push value}
  | "--param"::value::rest,options => do
    let (name,value) ← binding value
    parse rest {options with parameters := options.parameters.push (name,← natural value)}
  | "-I"::value::rest,options => parse rest {options with includes := options.includes.push value}
  | "--undef-zero"::rest,options => parse rest {options with undefZero := true}
  | "--no-aig"::rest,options => parse rest {options with aig := false}
  | "--no-prefix"::rest,options => parse rest {options with prefixEnabled := false}
  | "--no-physical"::rest,options => parse rest {options with physical := {options.physical with enabled := false}}
  | "--no-buffer"::rest,options => parse rest {options with physical := {options.physical with buffers := false}}
  | "--no-size"::rest,options => parse rest {options with physical := {options.physical with sizing := false}}
  | "--no-clone"::rest,options => parse rest {options with physical := {options.physical with cloning := false}}
  | "--full-sta"::rest,options => parse rest {options with physical := {options.physical with fullTiming := true}}
  | "--audit-incremental"::rest,options => parse rest {options with auditIncremental := true}
  | "--fanout-limit"::value::rest,options => do
    parse rest {options with physical := {options.physical with fanoutLimit := ← natural value}}
  | "--target-load-pf"::value::rest,options => do
    parse rest {options with physical := {options.physical with targetLoadPf := ← parseNumber value}}
  | "--sizing-rounds"::value::rest,options => do
    parse rest {options with physical := {options.physical with sizingRounds := ← natural value}}
  | "--area-recovery"::rest,options =>
    parse rest {options with mapping := {options.mapping with recovery73 := true}}
  | "--objective"::value::rest,options =>
    parse rest {options with mapping := {options.mapping with objective := value}}
  | "--cut-limit"::value::rest,options => do
    parse rest {options with mapping := {options.mapping with cutLimit := ← natural value}}
  | "--max-cut-inputs"::value::rest,options => do
    parse rest {options with mapping := {options.mapping with maxInputs := ← natural value}}
  | "--work-limit"::value::rest,options => do
    parse rest {options with mapping := {options.mapping with workLimit := ← natural value}}
  | "--clock-period-ns"::value::rest,options => do
    parse rest {options with constraints := {options.constraints with periodNs := ← parseNumber value}}
  | "--input-delay-ns"::value::rest,options => do
    parse rest {options with constraints := {options.constraints with inputDelayNs := ← parseNumber value}}
  | "--input-min-delay-ns"::value::rest,options => do
    parse rest {options with constraints := {options.constraints with inputMinDelayNs := ← parseNumber value}}
  | "--output-delay-ns"::value::rest,options => do
    parse rest {options with constraints := {options.constraints with outputDelayNs := ← parseNumber value}}
  | "--input-slew-ns"::value::rest,options => do
    parse rest {options with constraints := {options.constraints with inputSlewNs := ← parseNumber value}}
  | "--clock-slew-ns"::value::rest,options => do
    parse rest {options with constraints := {options.constraints with clockSlewNs := ← parseNumber value}}
  | "--output-load-pf"::value::rest,options => do
    parse rest {options with constraints := {options.constraints with outputLoadPf := ← parseNumber value}}
  | "--uncertainty-ns"::value::rest,options => do
    parse rest {options with constraints := {options.constraints with uncertaintyNs := ← parseNumber value}}
  | "--hold-uncertainty-ns"::value::rest,options => do
    parse rest {options with constraints := {options.constraints with holdUncertaintyNs := ← parseNumber value}}
  | arg::rest,options => do
    if arg.startsWith "-D" then
      let value := arg.drop 2
      let pair ← if value.contains '=' then binding value else pure (value,"1")
      parse rest {options with defines := options.defines.push pair}
    else if arg.startsWith "-I" && arg.length > 2 then
      parse rest {options with includes := options.includes.push (arg.drop 2)}
    else if arg.startsWith "-" then throw s!"unknown or incomplete option '{arg}'"
    else parse rest {options with sources := options.sources.push arg}

private def checked (result : Except String α) : IO α :=
  match result with | .ok value => pure value | .error message => throw (IO.userError message)

private def sdc (source : Backend.Circuit) (c : Constraints) : String := Id.run do
  let clockName : Option String := match source.flops[0]? with
    | none => none
    | some ff => match source.nodes[ff.clock]? with
      | some (Backend.Node.input name bit) =>
        let width := (source.inputs.find? (fun p => p.name == name)).map (fun p => p.bus.width) |>.getD 1
        some (if width == 1 then name else s!"{name}[{bit}]")
      | _ => none
  let header := "# Native V66 constraints. ns and pF; ideal interconnect and clock.\n"
  let create := match clockName with
    | some name => s!"create_clock -name native_clk -period {c.periodNs} " ++ "[get_ports {" ++ name ++ "}]\n"
    | none => s!"create_clock -name native_clk -period {c.periodNs}\n"
  let inputs := match clockName with
    | some _ => "[all_inputs -no_clocks]"
    | none => "[all_inputs]"
  return header ++ create ++
    s!"set_clock_uncertainty -setup {c.uncertaintyNs} [get_clocks native_clk]\n" ++
    s!"set_clock_uncertainty -hold {c.holdUncertaintyNs} [get_clocks native_clk]\n" ++
    (if clockName.isSome then s!"set_clock_transition {c.clockSlewNs} [get_clocks native_clk]\n" else "") ++
    s!"set_input_delay -clock native_clk -max {c.inputDelayNs} {inputs}\n" ++
    s!"set_input_delay -clock native_clk -min {c.inputMinDelayNs} {inputs}\n" ++
    s!"set_input_transition {c.inputSlewNs} {inputs}\n" ++
    s!"set_output_delay -clock native_clk -max {c.outputDelayNs} [all_outputs]\n" ++
    "set_output_delay -clock native_clk -min 0 [all_outputs]\n" ++
    s!"set_load {c.outputLoadPf} [all_outputs]\n"

private def manifest (source : Backend.Circuit) (mapped : MappedCircuit) (lib : Library) : Lean.Json :=
  (AsicExportV58.stateManifest source).mergeObj (Lean.Json.mkObj [
    ("native_mapping_schema",Lean.toJson "leaneda.native-state-bindings.v65"),
    ("mapped_flops",Lean.Json.arr (mapped.flops.map fun inst =>
      let cell := lib.seqCells[inst.cell]!
      let ff := mapped.source.flops[inst.sourceIndex]!
      Lean.Json.mkObj [
        ("source_index",Lean.toJson inst.sourceIndex),("cell",Lean.toJson cell.name),
        ("instance",Lean.toJson s!"{Lut6Emission.wirePrefix mapped.source}ff{inst.sourceIndex}"),
        ("q_wire",Lean.toJson ff.q),("d_wire",Lean.toJson ff.d),
        ("clock_wire",Lean.toJson ff.clock),("physical_reset_wire",Lean.toJson inst.resetWire),
        ("q_pin",Lean.toJson cell.output),("d_pin",Lean.toJson cell.data),
        ("clock_pin",Lean.toJson cell.clock),
        ("reset_pin",Lean.toJson (cell.reset.map (·.pin)))]))])

private def loadCorners (paths : Array System.FilePath) : IO (Array Library) := do
  let mut libraries : Array Library := #[]
  let jobs ← paths.mapM fun path => IO.asTask do
    let data ← IO.FS.readFile path
    pure (parseLiberty data)
  for i in [:jobs.size] do
    let res ← IO.ofExcept jobs[i]!.get
    let lib ← checked res
    libraries := libraries.push lib
  return libraries

-- Restricted single-driver scalar netlists. Every use must follow its driver.
-- Any other form goes through the general word elaborator.
private structure Scalar74 where
  nodes : Array Backend.Node := #[.const false, .const true]
  memo : Std.HashMap (Nat × Nat) Nat := {}

@[noinline] private def gate74 (s : Scalar74) (x y : Nat) : Nat × Scalar74 := Id.run do
  let key := (min x y,max x y)
  if let some w := s.memo[key]? then return (w,s)
  if x == y then
    if let .nand a b := s.nodes[x]! then
      if a == b then return (a,s)
  let n := s.nodes.size
  return (n,⟨s.nodes.push (.nand x y),s.memo.insert key n⟩)

private def term74 (m : Std.HashMap String Nat) (s : Scalar74) (e : RTL.Expr) :
    Option (Nat × Scalar74) := do
  match e with
  | .ident n => return (← m[n]?,s)
  | .lit x (some 1) => return (x % 2,s)
  | .unary "~" (.lit x (some 1)) => return (1 - x % 2,s)
  | .unary "~" (.ident n) =>
    let a ← m[n]?
    return gate74 s a a
  | _ => none

private def expr74 (m : Std.HashMap String Nat) (s : Scalar74) (e : RTL.Expr) :
    Option (Nat × Scalar74) := do
  if let .binary "&" l r := e then
    let (a,s) ← term74 m s l
    let (b,s) ← term74 m s r
    let (w,s) := gate74 s a b
    return gate74 s w w
  term74 m s e

private def direct74 (t : RTL.Module) : Option Backend.Circuit := do
  guard t.params.isEmpty
  let mut s : Scalar74 := {}
  let mut ports : Std.HashSet String := {}
  for p in t.ports do
    guard (!ports.contains p)
    ports := ports.insert p
  let mut declared : Std.HashSet String := {}
  let mut m : Std.HashMap String Nat := {}
  let mut ins := #[]
  let mut outs := #[]
  for item in t.items do
    match item with
    | .decl d =>
      guard (d.width.isNone && !d.signed && d.kind == "wire" && d.unpacked.isNone &&
             !declared.contains d.name && ports.contains d.name == d.dir.isSome)
      declared := declared.insert d.name
      if d.dir == some .input then
        guard d.init.isNone
        let n := s.nodes.size
        ins := ins.push (Backend.Port.mk d.name (Backend.Bus.ofArray #[n]))
        m := m.insert d.name n
        s := {s with nodes := s.nodes.push (.input d.name 0)}
      else
        if d.dir == some .output then outs := outs.push d.name
        if let some e := d.init then
          let (w,next) ← expr74 m s e
          s := next
          m := m.insert d.name w
    | .assign (.ident n) e =>
      guard (declared.contains n && !m.contains n)
      let (w,next) ← expr74 m s e
      s := next
      m := m.insert n w
    | _ => none
  guard (ins.size + outs.size == t.ports.size && m.size == declared.size)
  let mut outputs := #[]
  for n in outs do
    let w ← m[n]?
    outputs := outputs.push (Backend.Port.mk n (Backend.Bus.ofArray #[w]))
  return {name := t.name, portOrder := t.ports, nodes := s.nodes, inputs := ins, outputs}



private def run (args : List String) (shared : Option (Array System.FilePath × Array Library) := none) : IO UInt32 := do
  let args := if args.head? == some "native-asic" then args.drop 1 else args
  if args == ["--version"] then
    IO.println "LeanSynth 0.76.0 / Lean 4.19.0 / Native SystemVerilog and physical mapping"
    return 0
  if args.isEmpty || args == ["--help"] || args == ["-h"] then IO.println usage; return 0
  let options ← checked (parse args {})
  let paths := options.libraries
  let trace ← RunProfile.create true
  -- Destination admission precedes generation, so source and existing evidence
  -- files cannot be overwritten by an accidental output-directory choice.
  AsicExportV58.prepareDirectory options.directory
  let pp ← checked (← RunProfile.ioPhase trace "preprocess" "rtl" (Preprocess.preprocessFiles options.sources
    {defines := options.defines,includeDirs := options.includes}))
  let parsed ← checked (← RunProfile.purePhase trace "parse" "rtl" (fun _ => RTL.parse pp.source))
  let (modules,caseCount) ← checked (← RunProfile.purePhase trace "case_policy" "rtl" (fun _ => SourceCasePolicyV62.applyPolicy parsed))
  let some topModule := modules.find? (·.name == options.top)
    | throw (IO.userError s!"top module '{options.top}' was not found")
  let general := (← IO.getEnv "LS74_GENERAL") == some "1"
  let direct ← checked (← RunProfile.purePhase trace "scalar_admission" "rtl" (fun _ =>
    .ok (if !general && modules.size == 1 && options.parameters.isEmpty then direct74 topModule else none)))
  let (original,wordNodes,warnings) ← match direct with
    | some c => pure (c,0,Lean.Json.arr #[])
    | none => do
      let design ← checked (← RunProfile.purePhase trace "elaborate" "rtl" (fun _ =>
        Elab.elaborate modules options.top options.parameters {undefZero := options.undefZero,allowInit := false}))
      let synthesis ← checked (← RunProfile.purePhase trace "word_to_nand" "rtl" (fun _ =>
        Synth.synthesizeDetailed design {undefZero := options.undefZero,remainderMode := options.remainderMode}))
      let original := {synthesis.circuit with portOrder := topModule.ports}
      pure (original,synthesis.wordNodes,Lean.toJson design.warnings)
  if options.nandOnly then
    let reference ← checked (CheckedEmission.emit original)
    IO.FS.writeFile (options.directory / "reference_nand.v") reference.text
    JsonStreamV41.writeFile (options.directory / "state_manifest.json") (AsicExportV58.stateManifest original)
    JsonStreamV41.writeFile (options.directory / "report.json") (Lean.Json.mkObj [
      ("schema",Lean.toJson "leaneda.nand-only.v1"),
      ("top",Lean.toJson options.top),
      ("frontend_warnings",warnings),
      ("word_nodes",Lean.toJson wordNodes),
      ("source_statistics",Backend.statistics original),
      ("nand_text_readback_checked",Lean.toJson true),
      ("full_rtl_frontend_formally_verified",Lean.toJson false)])
    IO.println s!"Checked NAND output: {options.directory / "reference_nand.v"}"
    return 0
  let libraries ← match shared with
    | some (keys,libs) =>
      if keys != paths then throw (IO.userError "batch library mismatch")
      pure libs
    | none => loadCorners paths
  let lib := libraries[0]!
  let mappingOptions := { options.mapping with
    inputSlewNs := options.constraints.inputSlewNs
    outputLoadPf := options.constraints.outputLoadPf }
  let grouped := direct.isSome && original.nodes.size >= 5000 && (← IO.getEnv "LS74_SINGLE") != some "1"
  let optimized ← checked (← RunProfile.purePhase trace "proved_candidates_map_and_time" "native" (fun _ =>
    NativeOptimizeV66.run original libraries options.constraints mappingOptions {
      physical := {options.physical with batch74 := grouped, workLimit := options.mapping.workLimit}
      aig := options.aig
      «prefix» := options.prefixEnabled
      aigWorkLimit := options.mapping.workLimit }))
  let source := optimized.selected.reference
  let result := optimized.selected.mapping
  let physical := optimized.selected.repair
  let mapped := physical.design.mapped
  let aigStats := optimized.selected.checks.aigResult.map (fun r => r.statistics) |>.getD Lean.Json.null
  let reference ← checked (← RunProfile.purePhase trace "nand_emit_and_readback" "native" (fun _ => CheckedEmission.emit source))
  checked (NativeMappingV65.checkOriginal source result.circuit)
  let text ← checked (← RunProfile.purePhase trace "cell_emit_and_readback" "native" (fun _ =>
    NativePhysicalV66.verilog lib physical.design))
  checked (NativePhysicalV66.checkText lib physical.design text)
  JsonStreamV41.writeFile (options.directory / "physical_certificate.json") physical.certificate.toJson
  let mut timing : Array Lean.Json := #[]
  for i in [:libraries.size] do
    let t := optimized.selected.timings[i]!
    let j := t.toJson
    JsonStreamV41.writeFile (options.directory / s!"timing_{i}.json") j
    timing := timing.push (j.mergeObj (Lean.Json.mkObj [("source_liberty",Lean.toJson paths[i]!.toString)]))
  IO.FS.writeFile (options.directory / "reference_nand.v") reference.text
  IO.FS.writeFile (options.directory / "mapped.v") text
  IO.FS.writeFile (options.directory / "constraints.sdc") (sdc mapped.source options.constraints)
  JsonStreamV41.writeFile (options.directory / "state_manifest.json") (manifest source mapped lib)
  let report := Lean.Json.mkObj [
    ("schema",Lean.toJson "leaneda.native-asic.v76"),("version",Lean.toJson "0.76.0"),
    ("status",Lean.toJson "completed"),("top",Lean.toJson options.top),
    ("backend",Lean.toJson "native Lean mapping, certified physical repair and incremental NLDM timing"),
    ("external_synthesis_processes",Lean.toJson (0 : Nat)),
    ("source_files",Lean.toJson pp.sourceFiles),("parameters",Lean.toJson options.parameters),
    ("undef_zero",Lean.toJson options.undefZero),
    ("case_policy",Lean.toJson SourceCasePolicyV62.policyName),
    ("case_annotations_removed",Lean.toJson caseCount),
    ("batch_sizing",Lean.toJson grouped),("scalar_admitted",Lean.toJson direct.isSome),("frontend_warnings",warnings),
    ("full_rtl_frontend_formally_verified",Lean.toJson false),
    ("source_statistics",Backend.statistics original),("mapped_statistics",Backend.statistics mapped.source),
    ("word_nodes",Lean.toJson wordNodes),("aig",aigStats),
    ("selected_candidate",Lean.toJson optimized.selected.label),
    ("selected_evidence",optimized.selected.evidence),
    ("all_corner_constraints_met_in_model",Lean.toJson optimized.selected.metrics.feasible),
    ("prefix_recovery",optimized.prefixStats),
    ("candidate_evaluations",optimized.candidates),
    ("timing_work_all_completed_candidates",optimized.work.toJson),
    ("physical_repair",physical.toJson),
    ("constraints",Lean.Json.mkObj [
      ("period_ns",floatJson options.constraints.periodNs),
      ("input_delay_ns",floatJson options.constraints.inputDelayNs),
      ("input_min_delay_ns",floatJson options.constraints.inputMinDelayNs),
      ("output_delay_ns",floatJson options.constraints.outputDelayNs),
      ("input_slew_ns",floatJson options.constraints.inputSlewNs),
      ("clock_slew_ns",floatJson options.constraints.clockSlewNs),
      ("output_load_pf",floatJson options.constraints.outputLoadPf),
      ("setup_uncertainty_ns",floatJson options.constraints.uncertaintyNs),
      ("hold_uncertainty_ns",floatJson options.constraints.holdUncertaintyNs)]),
    ("map_objective",Lean.toJson options.mapping.objective),
    ("area",floatJson physical.metrics.area),
    ("area_unit",Lean.toJson "library area units"),
    ("cells",Lean.toJson (mapped.comb.size+mapped.flops.size)),
    ("comb_cells",Lean.toJson mapped.comb.size),("flops",Lean.toJson mapped.flops.size),
    ("candidate_pairs",Lean.toJson result.candidatePairs),("cut_matches",Lean.toJson result.cutMatches),
    ("primitive_fallback_candidates",Lean.toJson result.primitiveFallbacks),
    ("reset_inverters",Lean.toJson result.resetInverters),
    ("original_source_binding_checked",Lean.toJson true),
    ("all_cell_truth_tables_certified",Lean.toJson true),
    ("cell_cover_checked",Lean.toJson true),("flop_bindings_checked",Lean.toJson true),
    ("nand_text_readback_checked",Lean.toJson true),("mapped_text_readback_checked",Lean.toJson true),
    ("semantic_certificate",Lean.toJson "LeanEDA.Lut6Certificate.Certified + NativePhysicalV66.Certified; actual physical pin truth and rank induction; FF bindings and emitted bytes checked"),
    ("libraries",Lean.Json.arr (libraries.map fun library => Lean.Json.mkObj [
      ("name",Lean.toJson library.name),("comb_cells",Lean.toJson library.cells.size),
      ("sequential_cells",Lean.toJson library.seqCells.size),("skipped_count",Lean.toJson library.skipped.size),
      ("skipped",Lean.toJson library.skipped)])),
    ("timings",Lean.Json.arr timing)]
  JsonStreamV41.writeFile (options.directory / "report.json") report
  if options.auditIncremental then
    let started ← IO.monoNanosNow
    let mut audits : Array Lean.Json := #[]
    for i in [:physical.caches.size] do
      let cache := physical.caches[i]!
      checked (← RunProfile.purePhase trace "audit_incremental_vs_full" s!"corner_{i}" (fun _ => NativeTimingV66.audit cache))
      audits := audits.push (Lean.Json.mkObj [
        ("status",Lean.toJson "passed"),("corner",Lean.toJson cache.corner.name),
        ("all_wire_signals_and_loads_equal",Lean.toJson true),
        ("all_endpoints_and_electrical_equal",Lean.toJson true),
        ("fresh_incremental_initialization",Lean.toJson "exact equality"),
        ("preserved_v65_full_analysis",Lean.toJson "exact equality"),
        ("last_update_work",cache.stats.toJson)])
    let ended ← IO.monoNanosNow
    JsonStreamV41.writeFile (options.directory / "incremental_audit.json") (Lean.Json.mkObj [
      ("schema",Lean.toJson "leaneda.incremental-audit.v66"),("status",Lean.toJson "passed"),
      ("corners",Lean.Json.arr audits),("elapsed_ns",Lean.toJson (ended-started)),
      ("optimization_work_including_rejected_trials",physical.work.toJson),
      ("timing_work_all_completed_candidates",optimized.work.toJson)])
  let profile ← RunProfile.report trace "native-asic" options.top
  JsonStreamV41.writeFile (options.directory / "profile.json")
    (profile.mergeObj (Lean.Json.mkObj [("release",Lean.toJson "0.76.0")]))
  IO.println s!"Native ASIC completed: {options.top}; {mapped.comb.size} combinational cells, {mapped.flops.size} FF, area {physical.metrics.area}; {libraries.size} corners"
  IO.println s!"Report: {options.directory / "report.json"}"
  return 0

def main (args : List String) : IO UInt32 := do
  try
    if let "--batch" :: jobs :: common := args then
      let paths := common.toArray.map System.FilePath.mk
      if paths.isEmpty then throw (IO.userError "pass shared liberty paths after job file")
      let libs ← loadCorners paths
      let flags := common.flatMap fun x => ["--liberty",x]
      let lines := (← IO.FS.lines jobs).filter (fun l => !l.trim.isEmpty)
      let workers ← lines.mapM fun l => IO.asTask do
        let argv := (l.trim.splitOn " ").filter (· != "")
        let start ← IO.monoMsNow
        let rc ← run (argv ++ flags) (some (paths,libs))
        let stop ← IO.monoMsNow
        IO.println s!"job_ms {argv[1]!} {stop-start}"
        return rc
      for w in workers do
        let rc ← IO.ofExcept w.get
        if rc != 0 then return rc
      return 0
    return ← run args
  catch error =>
    IO.eprintln s!"LeanSynth V76: {error}"
    return (1 : UInt32)

