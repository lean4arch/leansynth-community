import Lean.Data.Json.Printer

/-!
# Buffered compact JSON output

The work-item traversal and object-field order follow Lean 4.19's
`Lean.Json.compress`. Only an individual scalar or object key is converted to
a complete string. Arrays and objects never create a `Format` or a complete
serialized subtree.

The ordinary output buffer contains at most `max 1 bufferBytes` UTF-8 bytes.
An individual rendered scalar/key larger than that limit is sent separately;
its allocation is unavoidable with the scalar renderer used here. This is a
buffer bound, not a bound on the existing JSON tree, traversal work list, or a
caller-provided output callback that retains its arguments.
-/

namespace LeanEDA.JsonStreamV41

open Lean

private def append (put : String → IO Unit) (limit : Nat)
    (buffer piece : String) : IO String := do
  if piece.utf8ByteSize > limit then
    unless buffer.isEmpty do put buffer
    put piece
    return ""
  else if buffer.utf8ByteSize + piece.utf8ByteSize > limit then
    unless buffer.isEmpty do put buffer
    return piece
  else
    return buffer ++ piece

open Lean.Json.CompressWorkItem in
private partial def loop (put : String → IO Unit) (limit : Nat)
    (buffer : String) : List Lean.Json.CompressWorkItem → IO Unit
  | [] => do
    unless buffer.isEmpty do put buffer
  | json value :: rest => do
    match value with
    | .arr elements =>
      let buffer ← append put limit buffer "["
      loop put limit buffer ((elements.map arrayElem).toListAppend (arrayEnd :: rest))
    | .obj fields =>
      let buffer ← append put limit buffer "{"
      let pending := fields.fold (init := []) (fun acc key value => objectField key value :: acc)
      loop put limit buffer (pending ++ [objectEnd] ++ rest)
    | scalar =>
      let buffer ← append put limit buffer scalar.compress
      loop put limit buffer rest
  | arrayElem value :: arrayEnd :: rest =>
    loop put limit buffer (json value :: arrayEnd :: rest)
  | arrayElem value :: rest =>
    loop put limit buffer (json value :: comma :: rest)
  | arrayEnd :: rest => do
    let buffer ← append put limit buffer "]"
    loop put limit buffer rest
  | objectField key value :: objectEnd :: rest => do
    let buffer ← append put limit buffer (Lean.Json.str key).compress
    let buffer ← append put limit buffer ":"
    loop put limit buffer (json value :: objectEnd :: rest)
  | objectField key value :: rest => do
    let buffer ← append put limit buffer (Lean.Json.str key).compress
    let buffer ← append put limit buffer ":"
    loop put limit buffer (json value :: comma :: rest)
  | objectEnd :: rest => do
    let buffer ← append put limit buffer "}"
    loop put limit buffer rest
  | comma :: rest => do
    let buffer ← append put limit buffer ","
    loop put limit buffer rest

/-- Write compact JSON in bounded chunks, without adding a newline.

The concatenated bytes have the ordering, escaping and scalar representation
of `Lean.Json.compress`. A zero buffer request uses one byte. A rendered
scalar/key exceeding the buffer is emitted alone. Callback failures propagate.
-/
def write (put : String → IO Unit) (json : Lean.Json)
    (bufferBytes : Nat := 65536) : IO Unit :=
  loop put (max 1 bufferBytes) "" [.json json]

/-- Replace a file with compact JSON followed by exactly one newline.
The caller owns parent-directory creation and any staged/atomic publication.
-/
def writeFile (path : System.FilePath) (json : Lean.Json) : IO Unit :=
  IO.FS.withFile path .write fun handle => do
    write handle.putStr json
    handle.putStr "\n"

/-- Write compact JSON and exactly one newline to the current stdout stream. -/
def println (json : Lean.Json) : IO Unit := do
  let stdout ← IO.getStdout
  write stdout.putStr json
  stdout.putStr "\n"

end LeanEDA.JsonStreamV41
