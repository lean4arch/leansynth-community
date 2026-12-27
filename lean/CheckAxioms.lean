import LeanEDA
import Lean.Util.CollectAxioms

/-! Audit the transitive axiom dependencies of theorems in this package.
Run from the Lake package root after building the LeanEDA library. -/

open Lean

set_option maxHeartbeats 0 in
run_cmd
  let env ← getEnv
  let mut state : Lean.CollectAxioms.State := {}
  let mut theoremCount := 0
  let mut modules : Array String := #[]
  for name in env.header.moduleNames, mod in env.header.moduleData do
    if name.toString.startsWith "LeanEDA." then
      modules := modules.push name.toString
      for c in mod.constants do
        match c with
        | .thmInfo _ =>
          theoremCount := theoremCount + 1
          state := (((Lean.CollectAxioms.collect c.name).run env).run state).2
        | _ => pure ()
  -- Catch accidental omissions from the umbrella import.
  for entry in ← System.FilePath.readDir "LeanEDA" do
    if entry.fileName.endsWith ".lean" then
      let moduleName := "LeanEDA." ++ entry.fileName.dropRight 5
      unless modules.contains moduleName do
        throwError "missing library import {moduleName}"
  unless !modules.isEmpty && theoremCount > 0 do
    throwError "empty theorem audit"
  logInfo m!"Modules = {modules.size}, theorem constants = {theoremCount}, transitive axioms = {state.axioms}"
  for ax in state.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "unexpected axiom {ax}"
