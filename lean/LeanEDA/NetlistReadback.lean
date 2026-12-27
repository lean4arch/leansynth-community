import LeanEDA.Backend
import Std

/-! Independent parser and structural checker for the emitted NAND2/DFF subset.
It does not call the RTL frontend, elaborator, Verilog emitter, or synthesizer.
The grammar accepts whitespace and line comments, but no additional Verilog
constructs. Canonical internal wire IDs are retained, never guessed by order. -/
namespace LeanEDA.NetlistReadback
open Backend

inductive NodeView where
  | const (value : Bool)
  | input (name : String) (bit : Nat)
  | state
  | nand (a b : Nat)
  deriving Repr, Inhabited, BEq, DecidableEq

structure Entry where
  id : Nat
  node : NodeView
  deriving Repr, Inhabited, BEq, DecidableEq

structure PortView where
  name : String
  width : Nat
  deriving Repr, Inhabited, BEq, DecidableEq

structure FlopView where
  q : Nat
  d : Nat
  clock : Nat
  asyncReset : Option (Nat × Bool × Bool) := none
  deriving Repr, Inhabited, BEq, DecidableEq

structure OutputBit where
  name : String
  bit : Nat
  wire : Nat
  deriving Repr, Inhabited, BEq, DecidableEq

structure Document where
  name : String
  portOrder : Array String := #[]
  inputs : Array PortView := #[]
  outputs : Array PortView := #[]
  nodes : Array Entry := #[]
  flops : Array FlopView := #[]
  initialValues : Array (Nat × Bool) := #[]
  outputBits : Array OutputBit := #[]
  deriving Repr, Inhabited, BEq, DecidableEq

def nodeView : Node → NodeView
  | .const b => .const b
  | .input name bit => .input name bit
  | .state _ _ => .state
  | .nand a b => .nand a b

def emitted (mask : Array Bool) (id : Nat) (node : Node) : Bool :=
  mask[id]?.getD false || match node with | .input .. => true | _ => false

/-- Structural projection, independent of text formatting and wire-name spelling. -/
def project (c : Circuit) : Document :=
  let mask := liveNodes c
  {name := c.name
   portOrder := if c.portOrder.isEmpty then (c.inputs ++ c.outputs).map (·.name) else c.portOrder
   inputs := c.inputs.map fun p => ⟨p.name,p.bus.width⟩
   outputs := c.outputs.map fun p => ⟨p.name,p.bus.width⟩
   nodes := (c.nodes.toList.zipIdx.filterMap fun (node,id) =>
     if emitted mask id node then some ⟨id,nodeView node⟩ else none).toArray
   flops := c.flops.map fun f => ⟨f.q,f.d,f.clock,f.asyncReset⟩
   initialValues := c.initialValues
   outputBits := (c.outputs.toList.flatMap fun p =>
     (p.bus.bits.toList.zipIdx.map fun (wire,bit) => ⟨p.name,bit,wire⟩)).toArray}

private def error (message : String) : Except String α :=
  .error ("netlist-readback: " ++ message)

private def skipComment : List Char → List Char
  | [] => []
  | '\n' :: rest => rest
  | _ :: rest => skipComment rest

private def asciiLetter (c : Char) : Bool :=
  ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

private def asciiDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

private def wordChar (c : Char) : Bool :=
  asciiLetter c || asciiDigit c || c == '_' || c == '$' || c == '\''

private def flushToken (token : List Char) (out : List String) : List String :=
  if token.isEmpty then out else String.mk token.reverse :: out

private def lexLoop : Nat → List Char → List Char → List String → Except String (List String)
  | 0, _, _, _ => error "tokenizer budget exhausted"
  | _+1, [], token, out => .ok (flushToken token out).reverse
  | fuel+1, '/'::'/'::rest, token, out =>
      lexLoop fuel (skipComment rest) [] (flushToken token out)
  | fuel+1, '<'::'='::rest, token, out =>
      lexLoop fuel rest [] ("<=" :: flushToken token out)
  | fuel+1, c::rest, token, out =>
      if c.isWhitespace then lexLoop fuel rest [] (flushToken token out)
      else if wordChar c then lexLoop fuel rest (c::token) out
      else if ['(',')','[',']',',',';',':','=','~','&','!','@'].contains c then
        lexLoop fuel rest [] (String.singleton c :: flushToken token out)
      else error s!"unsupported character '{c}'"

private def tokenize (text : String) : Except String (List String) :=
  lexLoop (text.length+1) text.toList [] []

/-- Conservative Verilog/SystemVerilog identifier profile. Keyword names were
checked against upstream Icarus `lexor_keyword.gperf`, the `GN_KEYWORDS_1364_*`
and `GN_KEYWORDS_1800_*` rows (including its compatibility-reserved `wone`):
https://github.com/steveicarus/iverilog/blob/master/lexor_keyword.gperf
Accessed 2026-11-25. This does not enable any additional source-language feature. -/
private def reserved : List String := [
  "always", "always_comb", "always_ff", "always_latch", "and", "assign", "automatic",
  "begin", "buf", "bufif0", "bufif1", "case", "casex", "casez", "cell", "cmos",
  "config", "deassign", "default", "defparam", "design", "disable", "edge", "else",
  "end", "endcase", "endconfig", "endfunction", "endgenerate", "endmodule", "endprimitive",
  "endspecify", "endtable", "endtask", "event", "for", "force", "forever", "fork",
  "function", "generate", "genvar", "highz0", "highz1", "if", "ifnone", "incdir",
  "include", "initial", "inout", "input", "instance", "integer", "join", "large",
  "liblist", "library", "localparam", "macromodule", "medium", "module", "nand",
  "negedge", "nmos", "nor", "noshowcancelled", "not", "notif0", "notif1", "or",
  "output", "parameter", "pmos", "posedge", "primitive", "pull0", "pull1", "pulldown",
  "pullup", "pulsestyle_onevent", "pulsestyle_ondetect", "rcmos", "real", "realtime",
  "reg", "release", "repeat", "rnmos", "rpmos", "rtran", "rtranif0", "rtranif1",
  "scalared", "showcancelled", "signed", "small", "specify", "specparam", "strong0",
  "strong1", "supply0", "supply1", "table", "task", "time", "tran", "tranif0", "tranif1",
  "tri", "tri0", "tri1", "triand", "trior", "trireg", "unsigned", "use", "uwire",
  "vectored", "wait", "wand", "weak0", "weak1", "while", "wire", "wor", "xnor", "xor",
  "logic", "bit", "int", "byte", "shortint", "longint", "struct", "union", "enum",
  "typedef", "package", "endpackage", "import", "export", "interface", "endinterface",
  "modport", "class", "endclass", "virtual", "const", "ref", "return", "void",
  "accept_on", "alias", "assert", "assume", "before", "bind", "bins",
  "binsof", "break", "chandle", "checker", "clocking", "constraint", "context",
  "continue", "cover", "covergroup", "coverpoint", "cross", "dist", "do",
  "endchecker", "endclocking", "endgroup", "endprogram", "endproperty", "endsequence", "eventually",
  "expect", "extends", "extern", "final", "first_match", "foreach", "forkjoin",
  "global", "iff", "ignore_bins", "illegal_bins", "implements", "implies", "inside",
  "interconnect", "intersect", "join_any", "join_none", "let", "local", "matches",
  "nettype", "new", "nexttime", "null", "packed", "priority", "program",
  "property", "protected", "pure", "rand", "randc", "randcase", "randsequence",
  "reject_on", "restrict", "s_always", "s_eventually", "s_nexttime", "s_until", "s_until_with",
  "sequence", "shortreal", "soft", "solve", "static", "string", "strong",
  "super", "sync_accept_on", "sync_reject_on", "tagged", "this", "throughout", "timeprecision",
  "timeunit", "type", "unique", "unique0", "until", "until_with", "untyped",
  "var", "wait_order", "weak", "wildcard", "with", "within", "wone"]

private def validIdentifier (name : String) : Bool :=
  match name.toList with
  | [] => false
  | first::rest => (asciiLetter first || first == '_') &&
      rest.all (fun c => asciiLetter c || asciiDigit c || c == '_' || c == '$') && !reserved.contains name

private structure ParseState where
  tokens : List String
  wirePrefix : Option String := none

private abbrev P := StateT ParseState (Except String)

private def fail (message : String) : P α := fun _ => error message

private def peek : P String := do return (← get).tokens.headD "<eof>"

private def takeToken : P String := do
  match (← get).tokens with
  | [] => fail "unexpected end of input"
  | token::rest => modify fun s => {s with tokens := rest}; return token

private def expect (token : String) : P Unit := do
  let got ← takeToken
  unless got == token do fail s!"expected '{token}', got '{got}'"

private def identifier : P String := do
  let name ← takeToken
  unless validIdentifier name do fail s!"invalid or reserved identifier '{name}'"
  return name

private def natural : P Nat := do
  let token ← takeToken
  -- Every accepted width/bit index is below 4096. Bound conversion work first.
  unless token.length ≤ 4 do fail "decimal index exceeds four-digit budget"
  match token.toNat? with
  | some value =>
    unless toString value == token do fail "noncanonical decimal index"
    return value
  | none => fail s!"expected decimal index, got '{token}'"

private def bitValue : P Bool := do
  match ← takeToken with
  | "1'b0" => return false
  | "1'b1" => return true
  | other => fail s!"expected a known one-bit binary literal, got '{other}'"

private def wire : P Nat := do
  let token ← identifier
  unless token.startsWith "__leaneda_w" do fail s!"expected internal wire, got '{token}'"
  let rest := (token.drop "__leaneda_w".length).toList
  let underscores := rest.takeWhile (· == '_')
  let digits := String.mk (rest.drop underscores.length)
  let wirePrefix := "__leaneda_w" ++ String.mk underscores
  -- Accepted wire IDs are below 1000000; avoid unbounded bignum conversion.
  unless digits.length ≤ 6 do fail "internal wire index exceeds six-digit budget"
  let id ← match digits.toNat? with
    | some n =>
      if toString n == digits && n < 1000000 then pure n
      else fail "noncanonical or over-budget internal wire ID"
    | none => fail "internal wire has no canonical numeric ID"
  match (← get).wirePrefix with
  | none => modify fun s => {s with wirePrefix := some wirePrefix}
  | some old => unless old == wirePrefix do fail "mixed internal wire prefixes"
  return id

private def headerPorts : Nat → Array String → P (Array String)
  | 0, _ => fail "header budget exhausted"
  | fuel+1, names => do
    if (← peek) == ")" then expect ")"; return names
    let name ← identifier
    let names := names.push name
    if (← peek) == ")" then expect ")"; return names
    expect ","
    if (← peek) == ")" then fail "trailing port comma"
    headerPorts fuel names

private def port : P PortView := do
  expect "["
  let high ← natural
  expect ":"
  let low ← natural
  unless low == 0 && high < 4096 do fail "port range must be descending [width-1:0], width <=4096"
  expect "]"
  let name ← identifier
  expect ";"
  return ⟨name,high+1⟩

private def node (state : Bool) : P Entry := do
  let id ← wire
  expect ";"
  if state then return ⟨id,.state⟩
  expect "assign"
  let lhs ← wire
  unless lhs == id do fail "wire assignment target differs from its declaration"
  expect "="
  let head ← peek
  let value ← if head == "1'b0" || head == "1'b1" then do
      pure (NodeView.const (← bitValue))
    else if (← peek) == "~" then do
      expect "~"; expect "("
      let a ← wire
      expect "&"
      let b ← wire
      expect ")"
      pure (.nand a b)
    else do
      let name ← identifier
      expect "["
      let bit ← natural
      expect "]"
      pure (.input name bit)
  expect ";"
  return ⟨id,value⟩

private def flop : P FlopView := do
  expect "@"; expect "("; expect "posedge"
  let clock ← wire
  if (← peek) == ")" then
    expect ")"
    let q ← wire
    expect "<="
    let d ← wire
    expect ";"
    return ⟨q,d,clock,none⟩
  expect "or"
  let edge ← takeToken
  unless edge == "posedge" || edge == "negedge" do fail "invalid reset edge"
  let reset ← wire
  expect ")"; expect "if"; expect "("
  let high := edge == "posedge"
  unless high do expect "!"
  let condition ← wire
  unless condition == reset do fail "reset condition and sensitivity differ"
  expect ")"
  let q ← wire
  expect "<="
  let value ← bitValue
  expect ";"; expect "else"
  let otherQ ← wire
  unless otherQ == q do fail "reset and ordinary assignments target different registers"
  expect "<="
  let d ← wire
  expect ";"
  return ⟨q,d,clock,some (reset,high,value)⟩

private def outputBit : P OutputBit := do
  let name ← identifier
  expect "["
  let bit ← natural
  expect "]"; expect "="
  let w ← wire
  expect ";"
  return ⟨name,bit,w⟩

private def body : Nat → Nat → Document → P Document
  | 0, _, _ => fail "statement budget exhausted"
  | fuel+1, phase, doc => do
    let token ← takeToken
    match token with
    | "endmodule" => return doc
    | "input" =>
      unless phase == 0 do fail "input declaration out of order"
      body fuel 0 {doc with inputs := doc.inputs.push (← port)}
    | "output" =>
      unless phase ≤ 1 do fail "output declaration out of order"
      body fuel 1 {doc with outputs := doc.outputs.push (← port)}
    | "wire" | "reg" =>
      unless phase ≤ 2 do fail "node declaration out of order"
      body fuel 2 {doc with nodes := doc.nodes.push (← node (token == "reg"))}
    | "always" =>
      unless phase ≤ 3 do fail "state process out of order"
      body fuel 3 {doc with flops := doc.flops.push (← flop)}
    | "initial" =>
      unless phase ≤ 4 do fail "initial assignment out of order"
      let q ← wire
      expect "="
      let value ← bitValue
      expect ";"
      body fuel 4 {doc with initialValues := doc.initialValues.push (q,value)}
    | "assign" =>
      body fuel 5 {doc with outputBits := doc.outputBits.push (← outputBit)}
    | other => fail s!"unsupported statement '{other}'"

/-- Independent structural well-formedness checks, including all driver and
reference identities. This is stricter than merely comparing node counts. -/
def validate (doc : Document) : Except String Unit := do
  let mut names : Std.HashSet String := {}
  let mut inputs : Std.HashMap String Nat := {}
  let mut outputs : Std.HashMap String Nat := {}
  for p in doc.inputs do
    if names.contains p.name then error "duplicate port declaration"
    names := names.insert p.name
    inputs := inputs.insert p.name p.width
  for p in doc.outputs do
    if names.contains p.name then error "duplicate port declaration"
    names := names.insert p.name
    outputs := outputs.insert p.name p.width
  unless doc.portOrder.size == names.size do error "header/declaration port counts differ"
  let mut ordered : Std.HashSet String := {}
  for name in doc.portOrder do
    unless names.contains name && !ordered.contains name do error "unknown or duplicated header port"
    ordered := ordered.insert name
  let mut nodes : Std.HashMap Nat NodeView := {}
  let mut inputBits : Std.HashSet (String × Nat) := {}
  let mut previous : Option Nat := none
  for entry in doc.nodes do
    if nodes.contains entry.id then error "duplicate node declaration"
    if let some prior := previous then
      unless prior < entry.id do error "node IDs must be strictly increasing"
    previous := some entry.id
    match entry.node with
    | .nand a b =>
      unless nodes.contains a && nodes.contains b do error "NAND references an undeclared or forward wire"
    | .input name bit =>
      match inputs[name]? with
      | none => error "input node references an undeclared input port"
      | some width => unless bit < width do error "input bit out of range"
      if inputBits.contains (name,bit) then error "duplicate primary-input bit binding"
      inputBits := inputBits.insert (name,bit)
    | _ => pure ()
    nodes := nodes.insert entry.id entry.node
  unless inputBits.size == (doc.inputs.toList.map (·.width)).sum do error "missing primary-input bit binding"
  let mut drivers : Std.HashSet Nat := {}
  for f in doc.flops do
    unless nodes[f.q]? == some .state do error "DFF q is not a declared register"
    unless nodes.contains f.d do error "DFF data references an undeclared wire"
    match nodes[f.clock]? with
    | some (.input ..) => pure ()
    | _ => error "DFF clock is not a primary input"
    if drivers.contains f.q then error "multiple DFF drivers"
    drivers := drivers.insert f.q
    if let some (r,_,_) := f.asyncReset then
      match nodes[r]? with
      | some (.input ..) => pure ()
      | _ => error "reset is not a primary input"
  for entry in doc.nodes do
    if entry.node == .state && !drivers.contains entry.id then error "register without DFF driver"
  let mut initialized : Std.HashSet Nat := {}
  for (q,_) in doc.initialValues do
    unless nodes[q]? == some .state do error "initial assignment target is not a register"
    if initialized.contains q then error "duplicate initial assignment"
    initialized := initialized.insert q
  let mut outputBits : Std.HashSet (String × Nat) := {}
  for binding in doc.outputBits do
    match outputs[binding.name]? with
    | none => error "assignment target is not an output port"
    | some width => unless binding.bit < width do error "output bit out of range"
    unless nodes.contains binding.wire do error "output references an undeclared wire"
    if outputBits.contains (binding.name,binding.bit) then error "duplicate output-bit driver"
    outputBits := outputBits.insert (binding.name,binding.bit)
  unless outputBits.size == (doc.outputs.toList.map (·.width)).sum do error "missing output-bit driver"
  let expectedBits := doc.outputs.toList.flatMap fun p => (List.range p.width).map fun bit => (p.name,bit)
  unless doc.outputBits.toList.map (fun b => (b.name,b.bit)) == expectedBits do
    error "output bit assignments are not in declaration/bit order"

/-- Parse only the deliberately small language produced by the current emitter. -/
def parse (text : String) : Except String Document := do
  let tokens ← tokenize text
  let action : P Document := do
    expect "module"
    let name ← identifier
    expect "("
    let names ← headerPorts (tokens.length+1) #[]
    expect ";"
    let doc ← body (tokens.length+1) 0 {name,portOrder := names}
    unless (← get).tokens.isEmpty do fail "tokens after endmodule"
    if let some wirePrefix := (← get).wirePrefix then
      if names.any (·.startsWith wirePrefix) then fail "internal wire wirePrefix conflicts with a port name"
    return doc
  let (doc,_) ← action {tokens}
  validate doc
  return doc

def topologyOK (nodes : Array Node) : Bool :=
  (List.range nodes.size).all fun i =>
    match nodes[i]? with
    | some (.nand a b) => decide (a < i ∧ b < i)
    | _ => true

/-- Success certifies the actual parsed artifact equals the independently
constructed live circuit projection. No text re-emission is used. -/
def check (c : Circuit) (text : String) : Except String Unit := do
  unless topologyOK c.nodes do error "reference circuit is not topological"
  let doc ← parse text
  if doc = project c then pure () else error "parsed artifact differs from circuit live projection"

structure Certified (c : Circuit) (text : String) where
  document : Document
  parsed : parse text = .ok document
  exact : document = project c
  topological : topologyOK c.nodes = true

/-- Proof fields are erased. Runtime work is the independent parse and exact
structural check, identical to the unchecked-result convenience entry. -/
def certify (c : Circuit) (text : String) : Except String (Certified c text) :=
  if ht : topologyOK c.nodes = true then
    match hp : parse text with
    | .error message => .error message
    | .ok doc =>
      if he : doc = project c then .ok ⟨doc,hp,he,ht⟩
      else error "parsed artifact differs from circuit live projection"
  else error "reference circuit is not topological"

/-- Independent gate-equation semantics of the parsed artifact. Input/state
leaves are supplied separately, rather than assumed equal at output wires. -/
def Entry.Holds (values : Nat → Bool) (entry : Entry) : Prop :=
  match entry.node with
  | .const b => values entry.id = b
  | .nand a b => values entry.id = !(values a && values b)
  | .input .. | .state => True

def Document.Realizes (doc : Document) (values : Nat → Bool) : Prop :=
  ∀ entry ∈ doc.nodes.toList, entry.Holds values

def Document.LeavesAgree (doc : Document) (left right : Nat → Bool) : Prop :=
  ∀ entry ∈ doc.nodes.toList,
    match entry.node with
    | .input .. | .state => left entry.id = right entry.id
    | _ => True

/-- The parser checks declaration/bit order, including every explicit output
name and bit index. Each port consumes its checked contiguous binding block. -/
def outputValuesAux : List PortView → List OutputBit → (Nat → Bool) →
    List (String × Nat × Nat)
  | [], _, _ => []
  | p::ports, bindings, values =>
    (p.name,p.width,(BitVec.ofNat p.width
      (LeanEDA.bitsValue ((bindings.take p.width).map fun b => values b.wire))).toNat) ::
      outputValuesAux ports (bindings.drop p.width) values

def Document.outputValues (doc : Document) (values : Nat → Bool) : List (String × Nat × Nat) :=
  outputValuesAux doc.outputs.toList doc.outputBits.toList values

private abbrev EvalState := Nat × Nat × Array Bool

/-- A separate executable evaluator over decoded statements and stable IDs.
Missing slots are inert false entries; every declared input/state advances its
own positional cursor. No producer evaluator is invoked. -/
def evalEntry (inputs states : Array Bool) (st : EvalState) (entry : Entry) : EvalState :=
  let value := match entry.node with
    | .const b => b
    | .input .. => inputs[st.1]?.getD false
    | .state => states[st.2.1]?.getD false
    | .nand a b => !(st.2.2[a]?.getD false && st.2.2[b]?.getD false)
  let ip := st.1 + match entry.node with | .input .. => 1 | _ => 0
  let sp := st.2.1 + match entry.node with | .state => 1 | _ => 0
  (ip,sp,(st.2.2 ++ Array.replicate (entry.id-st.2.2.size) false).push value)

def Document.evaluate (doc : Document) (inputs states : Array Bool) : Array Bool :=
  (doc.nodes.toList.foldl (evalEntry inputs states) (0,0,#[])).2.2

def Document.evaluateOutputs (doc : Document) (inputs states : Array Bool) : List (String × Nat × Nat) :=
  let values := doc.evaluate inputs states
  doc.outputValues fun wire => values[wire]?.getD false

end LeanEDA.NetlistReadback
