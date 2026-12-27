import Lean

/-! Native Liberty ingestion for the V65 ASIC path. Parsing, Boolean-function
enumeration and NLDM lookup execute in Lean. Unsupported state cells are
reported in `Library.skipped`; they never become combinational substitutes.
Time and capacitance are normalized to ns and pF. Area is preserved in the
library's area units. Supply Liberty data separately. -/
namespace LeanEDA.NativeLibertyV65

structure Table2D where
  x : Array Float := #[]
  y : Array Float := #[]
  values : Array Float := #[]
  deriving Repr, Inhabited

private def interval (axis : Array Float) (v : Float) : Nat × Nat × Float := Id.run do
  if axis.size < 2 then return (0,0,0)
  if v <= axis[0]! then return (0,0,0)
  let last := axis.size - 1
  if v >= axis[last]! then return (last,last,0)
  for i in [0:last] do
    if v <= axis[i+1]! then
      return (i,i+1,(v-axis[i]!) / (axis[i+1]!-axis[i]!))
  return (last,last,0)

/-- Bilinear interpolation with clamping at characterization boundaries.
The timing caller must record out-of-domain uses via `inDomain`; clamping is
not an assertion that a cell meets timing outside its characterized domain. -/
def Table2D.lookup (t : Table2D) (x y : Float) : Float :=
  let (xa,xb,wx) := interval t.x x
  let (ya,yb,wy) := interval t.y y
  let a := t.values[xa*t.y.size+ya]?.getD 0
  let b := t.values[xb*t.y.size+ya]?.getD 0
  let c := t.values[xa*t.y.size+yb]?.getD 0
  let d := t.values[xb*t.y.size+yb]?.getD 0
  (a*(1-wx)+b*wx)*(1-wy)+(c*(1-wx)+d*wx)*wy

private def extrapolationInterval (axis : Array Float) (v : Float) : Nat × Nat × Float := Id.run do
  if axis.size < 2 then return (0,0,0)
  let last := axis.size-1
  let mut lower := last-1
  for i in [0:last] do
    if v <= axis[i+1]! then
      lower := i
      break
  let upper := lower+1
  return (lower,upper,(v-axis[lower]!) / (axis[upper]!-axis[lower]!))

/-- Bilinear lookup with linear continuation of the nearest boundary segment
on each axis. Weights may be below zero or above one; negative table results
are preserved. A scalar axis contributes no slope. This matches the lookup
rule of OpenSTA's Table::findValueOrder2, including simultaneous extrapolation
on both axes. Callers still use `inDomain` to report extrapolated queries and
apply quantity-specific policies (such as nonnegative transition times). -/
def Table2D.lookupExtrapolated (t : Table2D) (x y : Float) : Float :=
  let (xa,xb,wx) := extrapolationInterval t.x x
  let (ya,yb,wy) := extrapolationInterval t.y y
  let a := t.values[xa*t.y.size+ya]?.getD 0
  let b := t.values[xb*t.y.size+ya]?.getD 0
  let c := t.values[xa*t.y.size+yb]?.getD 0
  let d := t.values[xb*t.y.size+yb]?.getD 0
  (a*(1-wx)+b*wx)*(1-wy)+(c*(1-wx)+d*wx)*wy

def Table2D.inDomain (t : Table2D) (x y : Float) : Bool :=
  !t.x.isEmpty && !t.y.isEmpty &&
  (t.x.size == 1 || (x >= t.x[0]! && x <= t.x[t.x.size-1]!)) &&
  (t.y.size == 1 || (y >= t.y[0]! && y <= t.y[t.y.size-1]!))

structure TimingArc where
  relatedPin : String := ""
  timingType : String := "combinational"
  timingSense : String := "non_unate"
  whenCondition : String := ""
  cellRise : Option Table2D := none
  cellFall : Option Table2D := none
  riseTransition : Option Table2D := none
  fallTransition : Option Table2D := none
  riseConstraint : Option Table2D := none
  fallConstraint : Option Table2D := none
  deriving Repr, Inhabited

structure Pin where
  name : String := ""
  capacitance : Float := 0
  maxTransition : Option Float := none
  arcs : Array TimingArc := #[]
  /-- Preserve edge-specific Liberty pin loads, normalized to pF. The scalar
  capacitance remains unchanged for mapping and callers without edge timing. -/
  riseCapacitance : Option Float := none
  fallCapacitance : Option Float := none
  deriving Repr, Inhabited

structure CombCell where
  name : String := ""
  area : Float := 0
  inputs : Array Pin := #[]
  output : String := ""
  /-- Bit r is the output for inputs[i] = bit i of r. -/
  truth : Nat := 0
  arcs : Array TimingArc := #[]
  maxCapacitance : Option Float := none
  maxTransition : Option Float := none
  deriving Repr, Inhabited

structure AsyncControl where
  pin : String := ""
  activeHigh : Bool := true
  value : Bool := false
  deriving Repr, Inhabited

structure SeqCell where
  name : String := ""
  area : Float := 0
  inputs : Array Pin := #[]
  output : String := ""
  data : String := ""
  clock : String := ""
  reset : Option AsyncControl := none
  /-- Output pin arcs include clock-to-Q. Input pin arcs carry setup/hold. -/
  arcs : Array TimingArc := #[]
  maxCapacitance : Option Float := none
  maxTransition : Option Float := none
  deriving Repr, Inhabited

structure Library where
  name : String := ""
  cells : Array CombCell := #[]
  seqCells : Array SeqCell := #[]
  defaultMaxTransition : Option Float := none
  timeUnitNs : Float := 1
  capacitanceUnitPf : Float := 1
  skipped : Array (String × String) := #[]
  deriving Repr, Inhabited

def Library.findComb (lib : Library) (name : String) : Option CombCell :=
  lib.cells.find? (·.name == name)

def Library.findSeq (lib : Library) (name : String) : Option SeqCell :=
  lib.seqCells.find? (·.name == name)

private def finite (v : Float) : Bool := !v.isNaN && !v.isInf

def parseNumber (s : String) : Except String Float := do
  let s := s.trim
  if s.isEmpty then throw "Liberty: empty number"
  let neg := s.startsWith "-"
  let unsigned := if neg || s.startsWith "+" then s.drop 1 else s
  let exponent := unsigned.toLower.splitOn "e"
  if exponent.length > 2 then throw s!"Liberty: invalid number '{s}'"
  let parts := exponent[0]!.splitOn "."
  if parts.length > 2 then throw s!"Liberty: invalid number '{s}'"
  let digits := String.intercalate "" parts
  let some mantissa := digits.toNat? | throw s!"Liberty: invalid number '{s}'"
  let decimals := if parts.length == 2 then parts[1]!.length else 0
  let e ← if exponent.length == 2 then
      match exponent[1]!.toInt? with
      | some v => pure v
      | none => throw s!"Liberty: invalid exponent '{s}'"
    else pure 0
  let value := Float.ofNat mantissa * Float.pow 10 (Float.ofInt (e-Int.ofNat decimals))
  let value := if neg then -value else value
  if !finite value then throw s!"Liberty: non-finite number '{s}'"
  return value

private structure Token where
  text : String := ""
  quoted : Bool := false
  deriving Inhabited

private structure ParseState where
  bytes : ByteArray
  position : Nat := 0

private abbrev Parser := StateT ParseState (Except String)

private def byteAt (s : ParseState) (offset : Nat := 0) : Nat :=
  (s.bytes[s.position+offset]?.getD 0).toNat

private def isSpace (n : Nat) : Bool := n == 32 || n == 9 || n == 10 || n == 13

private partial def skipSpace : Parser Unit := do
  let mut s ← get
  let mut again := true
  while again do
    again := false
    while s.position < s.bytes.size && (isSpace (byteAt s) || byteAt s == 92) do
      s := {s with position := s.position+1}
    if byteAt s == 47 && byteAt s 1 == 47 then
      s := {s with position := s.position+2}
      while s.position < s.bytes.size && byteAt s != 10 do
        s := {s with position := s.position+1}
      again := true
    else if byteAt s == 47 && byteAt s 1 == 42 then
      s := {s with position := s.position+2}
      while s.position < s.bytes.size && !(byteAt s == 42 && byteAt s 1 == 47) do
        s := {s with position := s.position+1}
      if s.position >= s.bytes.size then throw "Liberty: unterminated comment"
      s := {s with position := s.position+2}
      again := true
  set s

private def punctuation (n : Nat) : Bool :=
  n == 40 || n == 41 || n == 123 || n == 125 || n == 58 || n == 59 || n == 44

private def nextToken : Parser Token := do
  skipSpace
  let mut s ← get
  if s.position >= s.bytes.size then return ⟨"",false⟩
  if byteAt s == 34 then
    s := {s with position := s.position+1}
    let mut bytes := ByteArray.empty
    while s.position < s.bytes.size && byteAt s != 34 do
      if byteAt s == 92 && s.position+1 < s.bytes.size then
        s := {s with position := s.position+1}
        if byteAt s != 10 && byteAt s != 13 then bytes := bytes.push s.bytes[s.position]!
      else bytes := bytes.push s.bytes[s.position]!
      s := {s with position := s.position+1}
    if s.position >= s.bytes.size then throw "Liberty: unterminated quoted string"
    set {s with position := s.position+1}
    return ⟨String.fromUTF8! bytes,true⟩
  if punctuation (byteAt s) then
    let result := String.singleton (Char.ofNat (byteAt s))
    set {s with position := s.position+1}
    return ⟨result,false⟩
  let start := s.position
  while s.position < s.bytes.size && !isSpace (byteAt s) && !punctuation (byteAt s) && byteAt s != 34 do
    s := {s with position := s.position+1}
  if s.position == start then throw "Liberty: lexer made no progress"
  set s
  return ⟨String.fromUTF8! (s.bytes.extract start s.position),false⟩

private structure Group where
  name : String := ""
  args : Array String := #[]
  attrs : Array (String × String) := #[]
  calls : Array (String × Array String) := #[]
  children : Array Group := #[]
  deriving Inhabited

private def Group.attr (g : Group) (name : String) : Option String :=
  (g.attrs.find? (·.1 == name)).map Prod.snd

private def Group.call (g : Group) (name : String) : Option (Array String) :=
  (g.calls.find? (·.1 == name)).map Prod.snd

private def Group.child (g : Group) (name : String) : Option Group :=
  g.children.find? (·.name == name)

private def retainedGroup (name : String) : Bool :=
  ["library","cell","pin","ff","latch","ff_bank","statetable","timing",
   "lu_table_template","cell_rise","cell_fall","rise_transition","fall_transition",
   "rise_constraint","fall_constraint"].contains name

/-- Skip unneeded power/leakage/layout groups without allocating their tables. -/
private def skipGroup : Parser Unit := do
  let mut depth := 1
  let mut s ← get
  let mut quoted := false
  while s.position < s.bytes.size && depth > 0 do
    let n := byteAt s
    if quoted then
      if n == 92 && s.position+1 < s.bytes.size then
        s := {s with position := s.position+2}
      else
        if n == 34 then quoted := false
        s := {s with position := s.position+1}
    else if n == 34 then
      quoted := true
      s := {s with position := s.position+1}
    else if n == 47 && byteAt s 1 == 42 then
      s := {s with position := s.position+2}
      while s.position < s.bytes.size && !(byteAt s == 42 && byteAt s 1 == 47) do
        s := {s with position := s.position+1}
      if s.position >= s.bytes.size then throw "Liberty: unterminated skipped comment"
      s := {s with position := s.position+2}
    else if n == 47 && byteAt s 1 == 47 then
      while s.position < s.bytes.size && byteAt s != 10 do
        s := {s with position := s.position+1}
    else
      if n == 123 then depth := depth+1
      if n == 125 then depth := depth-1
      s := {s with position := s.position+1}
  if depth != 0 then throw "Liberty: unterminated group"
  set s

private partial def readArgs : Parser (Array String) := do
  let mut out := #[]
  let mut current := #[]
  let mut depth := 0
  while true do
    let tok ← nextToken
    if tok.text.isEmpty && !tok.quoted then throw "Liberty: unterminated arguments"
    if tok.text == ")" && !tok.quoted && depth == 0 then
      if !current.isEmpty then out := out.push (String.intercalate " " current.toList)
      return out
    if tok.text == "," && !tok.quoted && depth == 0 then
      out := out.push (String.intercalate " " current.toList)
      current := #[]
    else
      if tok.text == "(" && !tok.quoted then depth := depth+1
      if tok.text == ")" && !tok.quoted then depth := depth-1
      current := current.push tok.text
  throw "Liberty: unreachable argument parser state"

private partial def parseBody (name : String) (args : Array String) : Parser Group := do
  let mut out : Group := {name,args}
  while true do
    let key ← nextToken
    if key.text.isEmpty then throw s!"Liberty: unterminated group {name}"
    if key.text == "}" && !key.quoted then return out
    if key.text == ";" && !key.quoted then continue
    let kind ← nextToken
    if kind.text == ":" then
      let mut val := #[]
      while true do
        let token ← nextToken
        if token.text.isEmpty && !token.quoted then throw "Liberty: unterminated attribute"
        if token.text == ";" && !token.quoted then break
        val := val.push token.text
      out := {out with attrs := out.attrs.push (key.text,String.intercalate " " val.toList)}
    else if kind.text == "(" then
      let callArgs ← readArgs
      let close ← nextToken
      if close.text == ";" then
        out := {out with calls := out.calls.push (key.text,callArgs)}
      else if close.text == "{" then
        if retainedGroup key.text then
          let child ← parseBody key.text callArgs
          out := {out with children := out.children.push child}
        else skipGroup
      else throw s!"Liberty: expected semicolon or group body after {key.text}"
    else throw s!"Liberty: expected ':' or '(' after {key.text}, got {kind.text}"
  throw "Liberty: unreachable body parser state"

private def parseRoot (source : String) : Except String Group := do
  let action : Parser Group := do
    let tok ← nextToken
    if tok.text != "library" then throw "Liberty: expected library group"
    if (← nextToken).text != "(" then throw "Liberty: expected library name"
    let args ← readArgs
    if (← nextToken).text != "{" then throw "Liberty: expected library body"
    let root ← parseBody "library" args
    let tail ← nextToken
    if !tail.text.isEmpty then throw "Liberty: unsupported trailing content"
    return root
  return (← action {bytes := source.toUTF8}).1

private inductive BoolExpr where
  | variable : Nat → BoolExpr
  | constant : Bool → BoolExpr
  | neg : BoolExpr → BoolExpr
  | conj : BoolExpr → BoolExpr → BoolExpr
  | disj : BoolExpr → BoolExpr → BoolExpr
  | xor : BoolExpr → BoolExpr → BoolExpr
  deriving Inhabited

private def BoolExpr.eval (row : Nat) : BoolExpr → Bool
  | .variable i => row.testBit i
  | .constant v => v
  | .neg e => !(BoolExpr.eval row e)
  | .conj a b => BoolExpr.eval row a && BoolExpr.eval row b
  | .disj a b => BoolExpr.eval row a || BoolExpr.eval row b
  | .xor a b => BoolExpr.eval row a != BoolExpr.eval row b

private def boolTokens (source : String) : Array String := Id.run do
  let mut out := #[]
  let mut word := ""
  for ch in source.toList do
    if ch.isWhitespace || "()!~'&*|+^".contains ch then
      if !word.isEmpty then out := out.push word; word := ""
      if !ch.isWhitespace then out := out.push (String.singleton ch)
    else word := word.push ch
  if !word.isEmpty then out := out.push word
  return out

private structure BoolState where
  tokens : Array String
  inputs : Array String
  pos : Nat := 0

private abbrev BoolParser := StateT BoolState (Except String)
private def boolPeek : BoolParser String := return (← get).tokens[(← get).pos]?.getD ""
private def boolPop : BoolParser String := do
  let s ← get
  set {s with pos := s.pos+1}
  return s.tokens[s.pos]?.getD ""

private def boolAtomStart (s : String) : Bool :=
  !s.isEmpty && !["|","+","^","&","*",")","'"].contains s

mutual
  private partial def boolUnary : BoolParser BoolExpr := do
    let t ← boolPop
    let parsed : BoolExpr ← if t == "!" || t == "~" then pure (.neg (← boolUnary))
      else if t == "(" then do
        let e ← boolOr
        if (← boolPop) != ")" then throw "Liberty function: missing ')'"
        pure e
      else if t == "0" then pure (.constant false)
      else if t == "1" then pure (.constant true)
      else if let some i := (← get).inputs.findIdx? (· == t) then pure (.variable i)
      else throw s!"Liberty function: unknown pin '{t}'"
    let mut result := parsed
    while (← boolPeek) == "'" do
      let _ ← boolPop
      result := .neg result
    return result
  private partial def boolAnd : BoolParser BoolExpr := do
    let mut out ← boolUnary
    while true do
      let t ← boolPeek
      if t == "&" || t == "*" then
        let _ ← boolPop
        out := .conj out (← boolUnary)
      else if boolAtomStart t then out := .conj out (← boolUnary)
      else break
    return out
  private partial def boolXor : BoolParser BoolExpr := do
    let mut out ← boolAnd
    while (← boolPeek) == "^" do
      let _ ← boolPop
      out := .xor out (← boolAnd)
    return out
  private partial def boolOr : BoolParser BoolExpr := do
    let mut out ← boolXor
    while (← boolPeek) == "|" || (← boolPeek) == "+" do
      let _ ← boolPop
      out := .disj out (← boolXor)
    return out
end

private def parseFunction (inputs : Array String) (source : String) : Except String BoolExpr := do
  let (e,state) ← boolOr {tokens := boolTokens source,inputs}
  if state.pos != state.tokens.size then throw "Liberty function: trailing tokens"
  return e

def truthTable (inputs : Array String) (source : String) : Except String Nat := do
  if inputs.size > 6 then throw "Liberty function: more than six inputs"
  let e ← parseFunction inputs source
  let mut table := 0
  for row in [0:2^inputs.size] do
    if e.eval row then table := table + 2^row
  return table

private def attrNumber (g : Group) (name : String) : Except String (Option Float) :=
  (g.attr name).mapM parseNumber

-- Fast path for ordinary fixed-point NLDM entries. All other syntax
-- falls back to the general parser, including exponents and signed zero.
private def fixedEntry (raw : String) : Except String Float := do
  let mut n := 0
  let mut decimals := 0
  let mut fraction := false
  let mut count := 0
  let mut trailing := false
  for c in raw.toUTF8 do
    if c == 32 || c == 9 then
      if fraction || count > 0 then trailing := true
    else if trailing then return ← parseNumber raw
    else if c == 46 && !fraction then fraction := true
    else if c ≥ 48 && c ≤ 57 then
      n := n * 10 + (c.toNat - 48)
      count := count+1
      if fraction then decimals := decimals+1
    else return ← parseNumber raw
  if count == 0 || count > 16 then return ← parseNumber raw
  return Float.ofNat n * Float.pow 10 (Float.ofInt (-Int.ofNat decimals))

private def numbers (args : Array String) : Except String (Array Float) := do
  let mut result := #[]
  for line in args do
    for part in line.splitOn "," do
      if !part.trim.isEmpty then result := result.push (← fixedEntry part)
  return result

private def orderedAxis (axis : Array Float) : Bool := Id.run do
  if axis.isEmpty then return false
  for i in [0:axis.size] do
    if !finite axis[i]! || axis[i]! < 0 then return false
    if i > 0 && axis[i]! <= axis[i-1]! then return false
  return true

private def unitTime (s : String) : Except String Float := do
  let s := s.trim.toLower
  for (suffix,multiplier) in [("ns",1.0),("ps",0.001),("us",1000.0),("ms",1000000.0),("s",1000000000.0)] do
    if s.endsWith suffix then
      let v ← parseNumber (s.take (s.length-suffix.length))
      if v <= 0 then throw "Liberty: time unit must be positive"
      return v*multiplier
  throw s!"Liberty: unsupported time unit '{s}'"

private def unitCap (args : Array String) : Except String Float := do
  if args.size != 2 then throw "Liberty: capacitive_load_unit requires scale and unit"
  let scale ← parseNumber args[0]!
  if scale <= 0 then throw "Liberty: capacitance unit must be positive"
  match args[1]!.toLower.trim with
  | "pf" => return scale
  | "ff" => return scale*0.001
  | "nf" => return scale*1000
  | "uf" => return scale*1000000
  | "f" => return scale*1000000000000
  | other => throw s!"Liberty: unsupported capacitance unit '{other}'"

private structure Units where
  time : Float
  cap : Float
  templates : Array Group

private def table (units : Units) (arc : Group) (name : String) : Except String (Option Table2D) := do
  let some g := arc.child name | return none
  let templateName := g.args[0]?.getD ""
  let template := units.templates.find? (fun t => t.args[0]?.getD "" == templateName)
  let getIndex := fun key => (g.call key).orElse fun _ => template.bind (·.call key)
  let isConstraint := name.endsWith "constraint"
  let xvar := template.bind (·.attr "variable_1")
  let yvar := template.bind (·.attr "variable_2")
  if templateName != "scalar" then
    let wantedX := if isConstraint then "related_pin_transition" else "input_net_transition"
    let wantedY := if isConstraint then "constrained_pin_transition" else "total_output_net_capacitance"
    if xvar != some wantedX then throw s!"Liberty: unsupported {name} first axis {xvar}"
    if yvar.isSome && yvar != some wantedY then throw s!"Liberty: unsupported {name} second axis {yvar}"
  let x ← match getIndex "index_1" with
    | some v => numbers v
    | none => if templateName == "scalar" then pure #[0] else throw "Liberty: missing index_1"
  let y ← match getIndex "index_2" with
    | some v => numbers v
    | none => pure #[0]
  if !orderedAxis x || !orderedAxis y then throw "Liberty: unordered or empty table axis"
  let some vals := g.call "values" | throw "Liberty: missing table values"
  let values ← numbers vals
  if values.size != x.size*y.size then throw s!"Liberty: table dimensions {x.size} x {y.size} != {values.size}"
  return some {x := x.map (· * units.time), y := y.map (· * (if isConstraint then units.time else units.cap)), values := values.map (· * units.time)}

private def readArcs (units : Units) (pin : Group) : Except String (Array TimingArc) := do
  let mut arcs := #[]
  for g in pin.children do
    if g.name != "timing" then continue
    let related := (g.attr "related_pin").getD ""
    if related.isEmpty then continue
    let a : TimingArc := {
      relatedPin := related
      timingType := (g.attr "timing_type").getD "combinational"
      timingSense := (g.attr "timing_sense").getD "non_unate"
      whenCondition := (g.attr "when").getD ""
      cellRise := ← table units g "cell_rise"
      cellFall := ← table units g "cell_fall"
      riseTransition := ← table units g "rise_transition"
      fallTransition := ← table units g "fall_transition"
      riseConstraint := ← table units g "rise_constraint"
      fallConstraint := ← table units g "fall_constraint"
    }
    for name in related.splitOn " " do
      if !name.trim.isEmpty then arcs := arcs.push {a with relatedPin := name.trim}
  return arcs

private def readPin (units : Units) (g : Group) : Except String Pin := do
  let cap ← attrNumber g "capacitance"
  let rise ← attrNumber g "rise_capacitance"
  let fall ← attrNumber g "fall_capacitance"
  if [cap,rise,fall].any (fun value => value.any (· < 0)) then
    throw "Liberty: negative scalar or edge input capacitance"
  let capacitance := (cap.getD (max (rise.getD 0) (fall.getD 0)))*units.cap
  if capacitance < 0 then throw "Liberty: negative input capacitance"
  return { name := g.args[0]?.getD "", capacitance := capacitance, maxTransition := (← attrNumber g "max_transition").map (· * units.time), arcs := (← readArcs units g), riseCapacitance := rise.map (· * units.cap), fallCapacitance := fall.map (· * units.cap) }

private def singleLiteral (inputs : Array String) (source : String) : Except String (String × Bool) := do
  match ← parseFunction inputs source with
  | .variable i => return (inputs[i]!,true)
  | .neg (.variable i) => return (inputs[i]!,false)
  | _ => throw "Liberty: state control is not a single pin literal"

private inductive CellResult where
  | comb : CombCell → CellResult
  | seq : SeqCell → CellResult

private def readCell (units : Units) (g : Group) : Except String CellResult := do
  let name := g.args[0]?.getD ""
  if name.isEmpty then throw "unnamed cell"
  if (g.attr "dont_use").getD "false" == "true" then throw "dont_use"
  if g.child "latch" |>.isSome then throw "latch is unsupported"
  if g.child "ff_bank" |>.isSome then throw "ff_bank is unsupported"
  if g.child "statetable" |>.isSome then throw "statetable is unsupported"
  let some area ← attrNumber g "area" | throw "missing cell area"
  if area <= 0 then throw "nonpositive cell area"
  let pins := g.children.filter (·.name == "pin")
  let inputGroups := pins.filter (fun p => p.attr "direction" == some "input")
  let outputGroups := pins.filter (fun p => p.attr "direction" == some "output")
  if outputGroups.size != 1 then throw "requires exactly one output"
  if pins.size != inputGroups.size+outputGroups.size then throw "inout/unknown pin direction"
  let output := outputGroups[0]!
  if (output.attr "three_state").isSome then throw "three-state output"
  let some func := output.attr "function" | throw "missing output function"
  let inputs ← inputGroups.mapM (readPin units)
  let names := inputs.map (·.name)
  if names.toList.eraseDups.length != names.size then throw "duplicate input pin"
  let arcs ← readArcs units output
  let maxCapacitance := (← attrNumber output "max_capacitance").map (· * units.cap)
  let maxTransition := (← attrNumber output "max_transition").map (· * units.time)
  if let some ff := g.child "ff" then
    if (g.children.filter (·.name == "ff")).size != 1 then throw "multiple ff groups"
    if ff.args.size != 2 || func.trim != ff.args[0]! then throw "inverted/complex state output"
    let some next := ff.attr "next_state" | throw "missing FF next_state"
    let (data,dataHigh) ← singleLiteral names next
    if !dataHigh then throw "inverted next_state"
    let some clocked := ff.attr "clocked_on" | throw "missing FF clocked_on"
    let (clock,positive) ← singleLiteral names clocked
    if !positive then throw "negedge FF"
    if data == clock then throw "FF data and clock alias"
    if (ff.attr "clear").isSome && (ff.attr "preset").isSome then throw "combined clear/preset"
    let mut reset := none
    for (attr,value) in [("clear",false),("preset",true)] do
      if let some control := ff.attr attr then
        let (pin,activeHigh) ← singleLiteral names control
        if pin == data || pin == clock then throw "FF reset aliases data/clock"
        reset := some {pin,activeHigh,value : AsyncControl}
    let expected := 2 + (if reset.isSome then 1 else 0)
    if inputs.size != expected then throw "additional FF control pins"
    return .seq {name,area,inputs,output := output.args[0]?.getD "", data := data, clock := clock, reset := reset, arcs := arcs, maxCapacitance := maxCapacitance, maxTransition := maxTransition}
  else
    let truth ← truthTable names func
    if !inputs.isEmpty then
      for pin in inputs do
        if !(arcs.any fun a => a.relatedPin == pin.name && a.cellRise.isSome && a.cellFall.isSome &&
            a.riseTransition.isSome && a.fallTransition.isSome) then
          throw s!"missing complete NLDM propagation arc for {pin.name}"
    return .comb {name,area,inputs,output := output.args[0]?.getD "", truth := truth, arcs := arcs, maxCapacitance := maxCapacitance, maxTransition := maxTransition}

/-- Parse supported single-output cells; retain a reason for every rejected
cell. Syntax/unit errors reject the library, while unsupported cells are
excluded individually. No foreign parser, process or dynamic library is used. -/
def parseLiberty (source : String) : Except String Library := do
  let root ← parseRoot source
  if (root.attr "delay_model").getD "table_lookup" != "table_lookup" then
    throw "Liberty: only table_lookup delay model is supported"
  let some timeUnit := root.attr "time_unit" | throw "Liberty: missing time_unit"
  let some capUnit := root.call "capacitive_load_unit" | throw "Liberty: missing capacitive_load_unit"
  let timeUnitNs ← unitTime timeUnit
  let capacitanceUnitPf ← unitCap capUnit
  let units := {time := timeUnitNs, cap := capacitanceUnitPf, templates := root.children.filter (·.name == "lu_table_template") : Units}
  let mut lib : Library := {name := root.args[0]?.getD "", timeUnitNs := timeUnitNs, capacitanceUnitPf := capacitanceUnitPf, defaultMaxTransition := (← attrNumber root "default_max_transition").map (· * timeUnitNs)}
  let mut names : Std.HashSet String := {}
  for cell in root.children do
    if cell.name != "cell" then continue
    let name := cell.args[0]?.getD ""
    if names.contains name then throw s!"Liberty: duplicate cell {name}"
    names := names.insert name
    match readCell units cell with
    | .ok (.comb c) => lib := {lib with cells := lib.cells.push c}
    | .ok (.seq c) => lib := {lib with seqCells := lib.seqCells.push c}
    | .error reason => lib := {lib with skipped := lib.skipped.push (name,reason)}
  if lib.cells.isEmpty then throw "Liberty: no supported combinational cells"
  return lib

end LeanEDA.NativeLibertyV65
