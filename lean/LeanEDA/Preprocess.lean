import Lean
import Std

/-! Lean-native, token-aware Verilog preprocessing. No external preprocessor is
invoked. Conditional stacks are balanced per file; macro definitions are shared
across files and includes. Unsupported token-pasting/stringification is rejected. -/
namespace LeanEDA.Preprocess

structure Options where
  defines : Array (String × String) := #[]
  includeDirs : Array System.FilePath := #[]
  deriving Inhabited
structure Result where
  source : String
  sourceFiles : Array String
  ignoredDirectives : Array String
  deriving Inhabited, Repr
private structure Macro where
  params : Option (Array String) := none
  body : String := ""
  deriving Inhabited
private structure PPState where
  macros : Std.HashMap String Macro := {}
  sourceFiles : Array String := #[]
  ignoredDirectives : Array String := #[]
private structure Conditional where
  parent : Bool
  taken : Bool
  active : Bool
  hadElse : Bool := false
  deriving Inhabited
private abbrev PP := StateT PPState (ExceptT String IO)

private def idStart (c : Char) : Bool := c.isAlpha || c == '_' || c == '$'
private def idRest (c : Char) : Bool := idStart c || c.isDigit
private def segment (cs : Array Char) (a b : Nat) : String := String.mk (cs.extract a b).toList
private partial def scanName (cs : Array Char) (i : Nat) : Nat :=
  if i < cs.size && idRest cs[i]! then scanName cs (i+1) else i
private partial def skipSpace (cs : Array Char) (i : Nat) : Nat :=
  if i < cs.size && cs[i]!.isWhitespace then skipSpace cs (i+1) else i
private def validName (s : String) : Bool :=
  let cs := s.toList
  !cs.isEmpty && idStart (cs.headD '\x00') && cs.all idRest
private def active (conds : Array Conditional) : Bool :=
  if conds.isEmpty then true else conds.back!.active
private def whereAt (path : System.FilePath) (cs : Array Char) (i : Nat) : String :=
  let line := 1 + ((cs.extract 0 i).filter (· == '\n')).size
  s!"{path}:{line}"
private def blanks (cs : Array Char) (a b : Nat) : String :=
  String.mk ((cs.extract a b).toList.map fun c => if c == '\n' then '\n' else ' ')

private partial def quotedEnd (cs : Array Char) (i : Nat) : Except String Nat := do
  if i >= cs.size then throw "unterminated string"
  if cs[i]! == '\\' then quotedEnd cs (i+2)
  else if cs[i]! == '"' then return i+1
  else quotedEnd cs (i+1)
private partial def lineEnd (cs : Array Char) (i : Nat) : Nat :=
  if i < cs.size && cs[i]! != '\n' then lineEnd cs (i+1) else i
private partial def blockEnd (cs : Array Char) (i : Nat) : Except String Nat := do
  if i+1 >= cs.size then throw "unterminated block comment"
  if cs[i]! == '*' && cs[i+1]! == '/' then return i+2
  blockEnd cs (i+1)

private def stripComments (s : String) : Except String String := do
  let cs := s.toList.toArray
  let mut i := 0; let mut out := ""
  while i < cs.size do
    if cs[i]! == '"' then
      let j ← quotedEnd cs (i+1)
      out := out ++ segment cs i j; i := j
    else if cs[i]! == '/' && cs[i+1]?.getD '\x00' == '/' then
      let j := lineEnd cs (i+2)
      out := out ++ blanks cs i j; i := j
    else if cs[i]! == '/' && cs[i+1]?.getD '\x00' == '*' then
      let j ← blockEnd cs (i+2)
      out := out ++ blanks cs i j; i := j
    else
      out := out.push cs[i]!; i := i+1
  return out

/-- Read a directive through its physical newline, respecting backslash continuations. -/
private def directiveLine (cs : Array Char) (start : Nat) : Nat × String := Id.run do
  let mut i := start; let mut out := ""; let mut done := false
  while i < cs.size && !done do
    if cs[i]! == '\\' && cs[i+1]?.getD '\x00' == '\n' then
      out := out.push ' '; i := i+2
    else if cs[i]! == '\\' && cs[i+1]?.getD '\x00' == '\r' && cs[i+2]?.getD '\x00' == '\n' then
      out := out.push ' '; i := i+3
    else if cs[i]! == '\n' then
      i := i+1; done := true
    else out := out.push cs[i]!; i := i+1
  return (i,out)

/-- Balanced macro arguments; quoted strings and comments cannot split arguments. -/
private def arguments (cs : Array Char) (start : Nat) : Except String (Nat × Array String) := do
  if cs[start]?.getD '\x00' != '(' then throw "function macro requires an argument list"
  let mut i := start+1; let mut depth := 0
  let mut args := #[]; let mut arg := ""; let mut done := false
  while i < cs.size && !done do
    let c := cs[i]!
    if c == '"' then
      let j ← quotedEnd cs (i+1)
      arg := arg ++ segment cs i j; i := j
    else if c == '/' && cs[i+1]?.getD '\x00' == '*' then
      let j ← blockEnd cs (i+2)
      arg := arg ++ blanks cs i j; i := j
    else if c == '/' && cs[i+1]?.getD '\x00' == '/' then
      let j := lineEnd cs (i+2)
      arg := arg ++ blanks cs i j; i := j
    else if c == ')' && depth == 0 then
      args := args.push arg.trim; i := i+1; done := true
    else if c == ',' && depth == 0 then
      args := args.push arg.trim; arg := ""; i := i+1
    else
      if ['(','[','{'].contains c then depth := depth+1
      if [')',']','}'].contains c then
        if depth == 0 then throw "unbalanced macro argument"
        depth := depth-1
      arg := arg.push c; i := i+1
  if !done then throw "unterminated function macro invocation"
  return (i,args)

private def substitute (body : String) (params args : Array String) : Except String String := do
  let cs := body.toList.toArray
  let mut out := ""; let mut i := 0
  while i < cs.size do
    if cs[i]! == '"' then
      let j ← quotedEnd cs (i+1)
      out := out ++ segment cs i j; i := j
    else if idStart cs[i]! then
      let j := scanName cs i
      let name := segment cs i j
      if let some k := params.findIdx? (· == name) then out := out ++ args[k]!
      else out := out ++ name
      i := j
    else out := out.push cs[i]!; i := i+1
  return out

private partial def expand (macros : Std.HashMap String Macro) (source : String)
    (depth : Nat := 0) : Except String String := do
  if depth > 64 then throw "macro expansion exceeded depth 64 (possible recursion)"
  let cs := source.toList.toArray
  let mut i := 0; let mut out := ""
  while i < cs.size do
    if out.length > 10000000 then throw "macro expansion exceeds output limit"
    if cs[i]! == '"' then
      let j ← quotedEnd cs (i+1)
      out := out ++ segment cs i j; i := j
    else if cs[i]! == '`' then
      let j := scanName cs (i+1)
      let name := segment cs (i+1) j
      let some m := macros[name]? | throw s!"unknown macro '{name}'"
      let body ← match m.params with
        | none => pure m.body
        | some ps => do
          let (k,as) ← arguments cs (skipSpace cs j)
          let as := if ps.isEmpty && as.size == 1 && as[0]!.isEmpty then #[] else as
          if ps.size != as.size then throw s!"macro '{name}' expects {ps.size} arguments, received {as.size}"
          i := k
          substitute m.body ps as
      if m.params.isNone then i := j
      out := out ++ (← expand macros body (depth+1))
    else out := out.push cs[i]!; i := i+1
  return out

private def defineMacro (text : String) : Except String (String × Macro) := do
  let text ← stripComments text
  let cs := text.trimLeft.toList.toArray
  let n := scanName cs 0
  let name := segment cs 0 n
  if !validName name then throw "invalid macro name in define"
  let mut params := none; let mut bodyAt := n
  if cs[n]?.getD '\x00' == '(' then
    let (j,ps) ← arguments cs n
    let ps := if ps.size == 1 && ps[0]!.isEmpty then #[] else ps
    if !(ps.all validName) then throw "macro parameters must be identifiers"
    let mut seen : Std.HashSet String := {}
    for p in ps do
      if seen.contains p then throw "duplicate macro parameter"
      seen := seen.insert p
    params := some ps; bodyAt := j
  let body := (segment cs bodyAt cs.size).trim
  if (body.splitOn "``").length > 1 || (body.splitOn "`\"").length > 1 then
    throw "macro token-pasting/stringification is unsupported"
  return (name,⟨params,body⟩)

private def liftE (e : Except String α) : PP α := match e with
  | .ok a => pure a
  | .error e => throw e
private def readSource (path : System.FilePath) : PP String := do
  let r ← liftM (try pure (.ok (← IO.FS.readFile path)) catch e => pure (.error e.toString) : IO (Except String String))
  liftE r

mutual
private partial def processFile (path : System.FilePath) (opts : Options)
    (stack : Array String) : PP String := do
  let canonical ← liftM (IO.FS.realPath path)
  let key := canonical.toString
  if stack.contains key then throw s!"include cycle involving '{key}'"
  if stack.size > 64 then throw "include nesting exceeds 64"
  modify fun s => {s with sourceFiles := if s.sourceFiles.contains key then s.sourceFiles else s.sourceFiles.push key}
  processText canonical (← readSource canonical) opts (stack.push key)

private partial def processText (path : System.FilePath) (source : String) (opts : Options)
    (stack : Array String) : PP String := do
  let cs := source.toList.toArray
  let mut i := 0; let mut out := ""
  let mut conds : Array Conditional := #[]
  while i < cs.size do
    let c := cs[i]!
    if c == '/' && cs[i+1]?.getD '\x00' == '/' then
      let j := lineEnd cs (i+2)
      out := out ++ blanks cs i j; i := j
    else if c == '/' && cs[i+1]?.getD '\x00' == '*' then
      let j ← liftE (blockEnd cs (i+2))
      out := out ++ blanks cs i j; i := j
    else if c == '"' then
      let j ← liftE (quotedEnd cs (i+1))
      out := out ++ (if active conds then segment cs i j else blanks cs i j); i := j
    else if c == '`' then
      let start := i
      let j := scanName cs (i+1)
      let name := segment cs (i+1) j
      let isDirective := ["define","undef","ifdef","ifndef","elsif","else","endif","include","timescale","default_nettype","resetall"].contains name
      if isDirective then
        let (k,raw) := directiveLine cs j
        let arg := (← liftE (stripComments raw)).trim
        let loc := whereAt path cs i
        if name == "ifdef" || name == "ifndef" then
          if !validName arg then throw s!"{loc}: {name} requires one identifier"
          let defined := (← get).macros.contains arg
          let yes := if name == "ifndef" then !defined else defined
          conds := conds.push ⟨active conds,yes,active conds && yes,false⟩
        else if name == "elsif" then
          if conds.isEmpty then throw s!"{loc}: elsif without ifdef"
          if !validName arg then throw s!"{loc}: elsif requires one identifier"
          let old := conds.back!
          if old.hadElse then throw s!"{loc}: elsif after else"
          let yes := (← get).macros.contains arg
          conds := conds.set! (conds.size-1) {old with taken := old.taken || yes, active := old.parent && !old.taken && yes}
        else if name == "else" then
          if !arg.isEmpty then throw s!"{loc}: trailing text after else"
          if conds.isEmpty then throw s!"{loc}: else without ifdef"
          let old := conds.back!
          if old.hadElse then throw s!"{loc}: duplicate else"
          conds := conds.set! (conds.size-1) {old with taken := true, active := old.parent && !old.taken, hadElse := true}
        else if name == "endif" then
          if !arg.isEmpty then throw s!"{loc}: trailing text after endif"
          if conds.isEmpty then throw s!"{loc}: endif without ifdef"
          conds := conds.pop
        else if active conds then
          if name == "define" then
            let (mn,m) ← liftE (defineMacro raw)
            modify fun s => {s with macros := s.macros.insert mn m}
          else if name == "undef" then
            if !validName arg then throw s!"{loc}: undef requires one identifier"
            modify fun s => {s with macros := s.macros.erase arg}
          else if name == "include" then
            let target ← liftE (expand (← get).macros arg)
            let tc := target.trim.toList.toArray
            if tc.size < 2 || tc[0]! != '"' || tc[tc.size-1]! != '"' then
              throw s!"{loc}: include requires a quoted filename"
            let filename := segment tc 1 (tc.size-1)
            let parent := path.parent.getD (System.FilePath.mk ".")
            let candidates := #[parent / filename] ++ opts.includeDirs.map (· / filename)
            let mut found : Option System.FilePath := none
            for p in candidates do
              if found.isNone && (← liftM p.pathExists) then found := some p
            let some includePath := found | throw s!"{loc}: include file not found: {filename}"
            out := out ++ (← processFile includePath opts stack)
          else
            modify fun s => {s with ignoredDirectives := s.ignoredDirectives.push s!"{loc}: `{name} {arg}"}
        out := out ++ blanks cs start k
        i := k
      else if active conds then
        let macros := (← get).macros
        let some m := macros[name]? | throw s!"{whereAt path cs i}: unknown directive or macro '{name}'"
        let k ← match m.params with
          | none => pure j
          | some _ => Prod.fst <$> liftE (arguments cs (skipSpace cs j))
        let fragment ← liftE (expand macros (segment cs i k))
        out := out ++ fragment
        -- Preserve extra source newlines removed by a function-like macro.
        let oldLines := ((cs.extract i k).filter (· == '\n')).size
        let newLines := (fragment.toList.filter (· == '\n')).length
        out := out ++ String.mk (List.replicate (oldLines-newLines) '\n')
        i := k
      else
        out := out ++ blanks cs i j; i := j
    else
      -- Copy ordinary source in chunks. Besides avoiding needless allocations,
      -- this keeps the interpreted PP monad stack bounded on large RTL files.
      let mut stop := i+1
      while stop < cs.size && !['/', '"', '`'].contains cs[stop]! do stop := stop+1
      out := out ++ (if active conds then segment cs i stop else blanks cs i stop)
      i := stop
  if !conds.isEmpty then throw s!"{path}: unterminated conditional compilation block"
  return out
end

def preprocessFiles (files : Array System.FilePath) (opts : Options := {}) : IO (Except String Result) := do
  try
    let action : PP Result := do
      for (name,value) in opts.defines do
        if !validName name then throw s!"invalid command-line macro name '{name}'"
        modify fun s => {s with macros := s.macros.insert name ⟨none,value⟩}
      let mut source := ""
      for file in files do source := source ++ (← processFile file opts #[]) ++ "\n"
      let s ← get
      return ⟨source,s.sourceFiles,s.ignoredDirectives⟩
    let r ← (action.run {}).run
    return r.map Prod.fst
  catch e => return .error e.toString

end LeanEDA.Preprocess
