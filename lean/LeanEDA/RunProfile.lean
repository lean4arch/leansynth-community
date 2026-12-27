import Lean

/-! Optional execution measurements kept outside deterministic synthesis stats.
The stages are sequential and non-nested. Runtime admission checks are included
in their owning stages; erased Lean proof terms are not reported as timed work.
-/
namespace LeanEDA.RunProfile

structure Trace where
  enabled : Bool
  started : Nat
  stages : IO.Ref (Array Lean.Json)

def create (enabled : Bool) : IO Trace := do
  return ⟨enabled,← IO.monoNanosNow,← IO.mkRef #[]⟩

private def record (trace : Trace) (phase candidate : String)
    (started ended : Nat) (status : String) : IO Unit :=
  trace.stages.modify fun stages => stages.push (Lean.Json.mkObj [
    ("phase",Lean.toJson phase),("candidate",Lean.toJson candidate),
    ("start_ns",Lean.toJson (started-trace.started)),
    ("end_ns",Lean.toJson (ended-trace.started)),
    ("elapsed_ns",Lean.toJson (ended-started)),("status",Lean.toJson status)])

/-- The thunk starts inside the measured IO action, after the first timestamp. -/
@[noinline] private def force (action : Unit → Except String α) : IO (Except String α) :=
  pure (action ())

def purePhase (trace : Trace) (phase candidate : String)
    (action : Unit → Except String α) : IO (Except String α) := do
  if !trace.enabled then return action ()
  let started ← IO.monoNanosNow
  let result ← force action
  let status := match result with | .ok _ => "passed" | .error _ => "failed"
  let ended ← IO.monoNanosNow
  record trace phase candidate started ended status
  return result

def ioPhase (trace : Trace) (phase candidate : String) (action : IO α) : IO α := do
  if !trace.enabled then return ← action
  let started ← IO.monoNanosNow
  try
    let result ← action
    let ended ← IO.monoNanosNow
    record trace phase candidate started ended "passed"
    return result
  catch error =>
    let ended ← IO.monoNanosNow
    record trace phase candidate started ended "failed"
    throw error

def report (trace : Trace) (command top : String) : IO Lean.Json := do
  let ended ← IO.monoNanosNow
  return Lean.Json.mkObj [
    ("schema_version",Lean.toJson (1 : Nat)),("release",Lean.toJson "0.36.0"),
    ("command",Lean.toJson command),("top",Lean.toJson top),
    ("clock",Lean.toJson "monotonic-nanoseconds"),
    ("total_ns",Lean.toJson (ended-trace.started)),
    ("stages",Lean.Json.arr (← trace.stages.get)),
    ("scope",Lean.toJson "sequential runtime stages; admission checks included; erased proofs not timed")]

end LeanEDA.RunProfile
