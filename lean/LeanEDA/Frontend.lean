import Lean

/-!
Lean-native lexer and parser for the documented RTL subset.
No foreign parser or executable is used. Unsupported constructs fail closed.
All token-level diagnostics include a 1-based source line and column.
-/
namespace LeanEDA.RTL

inductive Expr where
  | ident : String → Expr
  | lit : Nat → Option Nat → Expr
  | unary : String → Expr → Expr
  | binary : String → Expr → Expr → Expr
  | mux : Expr → Expr → Expr → Expr
  | concat : Array Expr → Expr
  | replicate : Expr → Expr → Expr
  | index : Expr → Expr → Expr
  | slice : Expr → Expr → Expr → Expr
  /-- Internal elaboration cast; never parsed from source syntax. -/
  | cast : Nat → Expr → Expr
  | signed : Bool → Expr → Expr
  | coerce : Expr → Bool → Expr → Expr
  | call : String → Array Expr → Expr
  | undef : Nat → Nat → Option Nat → Expr
  | part : Expr → Expr → Expr → Bool → Expr
  | stringLit : String → Expr
  deriving Repr, Inhabited, Hashable

/-- Kernel-visible structural equality for nested RTL syntax. The automatic
    `BEq` derivation for this nested datatype is partial in Lean 4.19. -/
private theorem exprArraySize {α : Type} [SizeOf α] (xs : Array α) : sizeOf xs = 1 + sizeOf xs.toList := by
  cases xs
  rfl

mutual
  def decEqExpr (a b : Expr) : Decidable (a = b) := by
    cases a <;> cases b
    all_goals try { apply isFalse; intro h; cases h; done }
    case ident.ident a b => exact decidable_of_iff (a = b) (by simp)
    case lit.lit a w b v => exact decidable_of_iff (a = b ∧ w = v) (by simp)
    case unary.unary op a op' b =>
      letI := decEqExpr a b
      exact decidable_of_iff (op = op' ∧ a = b) (by simp)
    case binary.binary op a b op' c d =>
      letI := decEqExpr a c
      letI := decEqExpr b d
      exact decidable_of_iff (op = op' ∧ a = c ∧ b = d) (by simp)
    case mux.mux a b c d e f =>
      letI := decEqExpr a d
      letI := decEqExpr b e
      letI := decEqExpr c f
      exact decidable_of_iff (a = d ∧ b = e ∧ c = f) (by simp)
    case concat.concat xs ys =>
      letI := decEqExprList xs.toList ys.toList
      letI : Decidable (xs = ys) := decidable_of_iff _ Array.toList_inj
      exact decidable_of_iff (xs = ys) (by simp)
    case replicate.replicate a b c d =>
      letI := decEqExpr a c
      letI := decEqExpr b d
      exact decidable_of_iff (a = c ∧ b = d) (by simp)
    case index.index a b c d =>
      letI := decEqExpr a c
      letI := decEqExpr b d
      exact decidable_of_iff (a = c ∧ b = d) (by simp)
    case slice.slice a b c d e f =>
      letI := decEqExpr a d
      letI := decEqExpr b e
      letI := decEqExpr c f
      exact decidable_of_iff (a = d ∧ b = e ∧ c = f) (by simp)
    case cast.cast w a v b =>
      letI := decEqExpr a b
      exact decidable_of_iff (w = v ∧ a = b) (by simp)
    case signed.signed s a t b =>
      letI := decEqExpr a b
      exact decidable_of_iff (s = t ∧ a = b) (by simp)
    case coerce.coerce a s b c t d =>
      letI := decEqExpr a c
      letI := decEqExpr b d
      exact decidable_of_iff (a = c ∧ s = t ∧ b = d) (by simp)
    case call.call f xs g ys =>
      letI := decEqExprList xs.toList ys.toList
      letI : Decidable (xs = ys) := decidable_of_iff _ Array.toList_inj
      exact decidable_of_iff (f = g ∧ xs = ys) (by simp)
    case undef.undef a b w c d v =>
      exact decidable_of_iff (a = c ∧ b = d ∧ w = v) (by simp)
    case part.part a b c p d e f q =>
      letI := decEqExpr a d
      letI := decEqExpr b e
      letI := decEqExpr c f
      exact decidable_of_iff (a = d ∧ b = e ∧ c = f ∧ p = q) (by simp)
    case stringLit.stringLit a b =>
      exact decidable_of_iff (a = b) (by simp)
  termination_by sizeOf a
  decreasing_by
    all_goals simp_wf
    all_goals try simp only [exprArraySize]
    all_goals omega

  def decEqExprList (xs ys : List Expr) : Decidable (xs = ys) := by
    cases xs with
    | nil =>
      cases ys with
      | nil => exact isTrue rfl
      | cons _ _ => exact isFalse (by intro h; cases h)
    | cons x xs =>
      cases ys with
      | nil => exact isFalse (by intro h; cases h)
      | cons y ys =>
        letI := decEqExpr x y
        letI := decEqExprList xs ys
        exact decidable_of_iff (x = y ∧ xs = ys) (by simp)
  termination_by sizeOf xs
  decreasing_by
    all_goals simp_wf
    all_goals try simp only [exprArraySize]
    all_goals omega
end

instance instDecidableEqExpr : DecidableEq Expr := decEqExpr

instance instBEqExpr : BEq Expr := ⟨fun a b => decide (a = b)⟩

instance instLawfulBEqExpr : LawfulBEq Expr where
  eq_of_beq := by
    intro a b h
    exact of_decide_eq_true h
  rfl := by
    intro a
    exact decide_eq_true rfl

inductive Dir where
  | input
  | output
  deriving Repr, Inhabited, BEq

structure Decl where
  name : String
  dir : Option Dir := none
  width : Option (Expr × Expr) := none
  kind : String := "wire"
  signed : Bool := false
  unpacked : Option (Expr × Expr) := none
  init : Option Expr := none
  deriving Repr, Inhabited

inductive Stmt where
  | block : Array Stmt → Stmt
  | assign : Expr → Expr → Bool → Stmt
  | branch : Expr → Stmt → Stmt → Stmt
  | caseOf : Expr → Array (Array Expr × Stmt) → Option Stmt → Stmt
  /-- A source synthesis directive, retained for an explicit elaboration policy. -/
  | fullCase : Stmt → Stmt
  /-- The final flag records an `int`/`integer` declaration scoped to this loop. -/
  | forLoop : String → Expr → Expr → Expr → Stmt → Bool → Stmt
  | call : String → Array Expr → Stmt
  | repeat : Expr → Stmt → Stmt
  | skip
  deriving Repr, Inhabited

inductive Item where
  | decl : Decl → Item
  | assign : Expr → Expr → Item
  | process : Option String → Stmt → Item
  | param : String → Expr → Item
  | inst : String → String → Array (String × Expr) → Array (String × Expr) → Item
  | genBlock : String → Array Item → Item
  | genIf : Expr → Array Item → Array Item → Item
  | genFor : String → Expr → Expr → Expr → Array Item → Item
  | initial : Stmt → Item
  | func : String → Option (Expr × Expr) → Bool → Array Decl → Stmt → Item
  | task : String → Array Decl → Stmt → Item
  | asyncProcess : String → String → Bool → Stmt → Item
  deriving Repr, Inhabited

structure Module where
  name : String
  params : Array (String × Expr) := #[]
  ports : Array String := #[]
  items : Array Item := #[]
  deriving Repr, Inhabited

structure Token where
  text : String
  line : Nat
  col : Nat
  deriving Repr, Inhabited

private def idStart (c : Char) : Bool := c.isAlpha || c == '_' || c == '$'
private def idRest (c : Char) : Bool := idStart c || c.isDigit
private def numRest (c : Char) : Bool := c.isAlphanum || c == '_' || c == '\''
private def nextPos (c : Char) (line col : Nat) : Nat × Nat :=
  if c == '\n' then (line + 1, 1) else (line, col + 1)

private partial def scanWhile (cs : Array Char) (i : Nat) (p : Char → Bool) : Nat :=
  if i < cs.size && p (cs.getD i '\x00') then scanWhile cs (i+1) p else i

private def segment (cs : Array Char) (start stop : Nat) : String :=
  String.mk ((cs.extract start stop).toList)

private partial def skipLine (cs : Array Char) (i line col : Nat) : Nat × Nat × Nat :=
  if i < cs.size && cs.getD i '\x00' != '\n' then skipLine cs (i+1) line (col+1)
  else (i,line,col)

private partial def skipBlock (cs : Array Char) (i line col startLine startCol : Nat) :
    Except String (Nat × Nat × Nat) := do
  if i >= cs.size then
    throw s!"{startLine}:{startCol}: unterminated block comment"
  if cs.getD i '\x00' == '*' && cs.getD (i+1) '\x00' == '/' then
    return (i+2,line,col+2)
  let (line',col') := nextPos (cs.getD i '\x00') line col
  skipBlock cs (i+1) line' col' startLine startCol

private partial def skipAttribute (cs : Array Char) (i line col : Nat) : Except String (Nat × Nat × Nat) := do
  if i >= cs.size then throw s!"{line}:{col}: unterminated synthesis attribute"
  if cs.getD i '\x00' == '*' && cs.getD (i+1) '\x00' == ')' then return (i+2,line,col+2)
  let (l,c) := nextPos (cs.getD i '\x00') line col
  skipAttribute cs (i+1) l c

/-- `full_case` changes the synthesis contract and must not disappear with
nonfunctional hints such as `keep` or `parallel_case`. Nonconstant values are
rejected rather than guessed. -/
private def fullCaseAttribute (body : String) : Except String Bool := do
  let mut enabled := false
  for attr in body.splitOn "," do
    let parts := (attr.splitOn "=").map (fun s => String.mk (s.toList.filter (!·.isWhitespace)))
    match parts with
    | ["full_case"] => enabled := true
    | ["full_case",value] =>
      if value == "1" || value == "1'b1" then enabled := true
      else if value != "0" && value != "1'b0" then
        throw "full_case attribute requires a constant Boolean value"
    | "full_case" :: _ => throw "malformed full_case attribute"
    | _ => pure ()
  return enabled

private def scanAttribute (cs : Array Char) (i line col : Nat) :
    Except String (Nat × Nat × Nat × Bool) := do
  let (j,l,k) ← skipAttribute cs (i+2) line (col+2)
  let enabled ← fullCaseAttribute (segment cs (i+2) (j-2))
  return (j,l,k,enabled)

private partial def scanString (cs : Array Char) (i line col : Nat) (escaped : Bool) : Except String (Nat × Nat × Nat) := do
  if i >= cs.size then throw s!"{line}:{col}: unterminated string"
  let c := cs.getD i '\x00'
  if c == '"' && !escaped then return (i+1,line,col+1)
  let (l,k) := nextPos c line col
  scanString cs (i+1) l k (c == '\\' && !escaped)

private partial def skipWhite (cs : Array Char) (i line col : Nat) : Nat × Nat × Nat :=
  if i < cs.size && (cs.getD i '\x00').isWhitespace then
    let (l,c) := nextPos (cs.getD i '\x00') line col
    skipWhite cs (i+1) l c
  else (i,line,col)

private def lexLoop (cs : Array Char) (start startLine startCol : Nat) (initial : Array Token) :
    Except String (Array Token) := Id.run do
  let mut i := start
  let mut line := startLine
  let mut col := startCol
  let mut acc := initial
  while i < cs.size do
    let c := cs.getD i '\x00'
    if c.isWhitespace then
      let (l,k) := nextPos c line col
      i := i+1; line := l; col := k
      continue
    if c == '/' && cs.getD (i+1) '\x00' == '/' then
      let (j,l,k) := skipLine cs (i+2) line (col+2)
      i := j; line := l; col := k
      continue
    if c == '/' && cs.getD (i+1) '\x00' == '*' then
      match skipBlock cs (i+2) line (col+2) line col with
      | .error e => return .error e
      | .ok (j,l,k) => i := j; line := l; col := k
      continue
    if c == '(' && cs.getD (i+1) '\x00' == '*' && (acc.back?.map (·.text)).getD "" != "@" then
      match scanAttribute cs i line col with
      | .error e => return (Except.error s!"{line}:{col}: {e}" : Except String (Array Token))
      | .ok (j,l,k,enabled) =>
        acc := if enabled then acc.push ⟨"<full_case>",line,col⟩ else acc
        i := j; line := l; col := k
      continue
    if c == '"' then
      match scanString cs (i+1) line (col+1) false with
      | .error e => return .error e
      | .ok (stop,l,k) =>
        acc := acc.push ⟨segment cs i stop,line,col⟩
        i := stop; line := l; col := k
      continue
    if idStart c then
      let stop := scanWhile cs (i+1) idRest
      acc := acc.push ⟨segment cs i stop,line,col⟩
      col := col+stop-i; i := stop
      continue
    if c.isDigit || c == '\'' then
      let firstStop := scanWhile cs (i+1) numRest
      let based := (segment cs i firstStop).contains '\''
      let stop := if based then scanWhile cs firstStop (fun c => numRest c || c == '?') else firstStop
      let raw := segment cs i stop
      let prefixOnly := match raw.splitOn "'" with
        | [_,rest] => ["b","o","d","h","sb","so","sd","sh","B","O","D","H","sB","sO","sD","sH"].contains rest
        | _ => false
      if prefixOnly then
        let (j,l,k) := skipWhite cs stop line (col+stop-i)
        let finish := scanWhile cs j (fun c => numRest c || c == '?')
        if finish == j then return .error s!"{line}:{col}: expected digits after literal base"
        acc := acc.push ⟨raw ++ segment cs j finish,line,col⟩
        i := finish; line := l; col := k+finish-j
      else
        acc := acc.push ⟨raw,line,col⟩
        col := col+stop-i; i := stop
      continue
    let three := segment cs i (min (i+3) cs.size)
    if ["===", "!==", "<<<", ">>>"].contains three then
      acc := acc.push ⟨three,line,col⟩
      i := i+3; col := col+3
      continue
    let two := segment cs i (min (i+2) cs.size)
    if ["<=", ">=", "==", "!=", "&&", "||", "<<", ">>", "**", "~&", "~|", "~^", "^~", "+:", "-:", "++", "--", "+=", "-="].contains two then
      acc := acc.push ⟨two,line,col⟩
      i := i+2; col := col+2
      continue
    if "()[]{};,:.#@=+-*/%&|^~!<>?".contains c then
      acc := acc.push ⟨String.singleton c,line,col⟩
      i := i+1; col := col+1
      continue
    return .error s!"{line}:{col}: unsupported character '{c}'"
  return .ok (acc.push ⟨"<eof>",line,col⟩)

def tokenize (source : String) : Except String (Array Token) :=
  lexLoop source.toList.toArray 0 1 1 #[]

structure ParseState where
  tokens : Array Token
  pos : Nat := 0
  packedRows : Std.HashMap String (Nat × Nat) := {}
  deriving Inhabited

abbrev Parser (α : Type) := StateT ParseState (Except String) α

private def current : Parser Token := do
  let s ← get
  return s.tokens.getD s.pos ⟨"<eof>",1,1⟩
private def peek : Parser String := return (← current).text
private def fail {α : Type} (msg : String) : Parser α := do
  let t ← current
  throw s!"{t.line}:{t.col}: {msg}; found '{t.text}'"
private def pop : Parser String := do
  let s ← get
  if s.pos >= s.tokens.size then fail "unexpected end of input"
  let t := s.tokens.getD s.pos ⟨"<eof>",1,1⟩
  set {s with pos := s.pos+1}
  return t.text
private def accept (s : String) : Parser Bool := do
  if (← peek) == s then
    let _ ← pop
    return true
  return false
private def expect (s : String) : Parser Unit := do
  unless ← accept s do fail s!"expected '{s}'"

private def reserved : List String := [
  "module", "endmodule", "input", "output", "inout", "wire", "reg", "logic", "signed", "unsigned",
  "parameter", "localparam", "integer", "int", "assign", "always", "always_comb", "always_ff", "always_latch",
  "begin", "end", "if", "else", "case", "casez", "casex", "endcase", "default", "posedge", "negedge",
  "or", "generate", "endgenerate", "genvar", "for", "while", "repeat", "forever", "initial", "function",
  "endfunction", "task", "endtask", "typedef", "struct", "enum", "package", "endpackage", "import", "interface"]

private def name : Parser String := do
  let t ← peek
  match t.toList with
  | [] => fail "expected identifier"
  | c::cs =>
    if idStart c && cs.all idRest && !reserved.contains t then pop
    else fail "expected identifier (keyword or unsupported construct encountered)"

private def digit (c : Char) : Option Nat :=
  if c >= '0' && c <= '9' then some (c.toNat-'0'.toNat)
  else if c.toLower >= 'a' && c.toLower <= 'f' then some (c.toLower.toNat-'a'.toNat+10)
  else none

private def digits (base : Nat) (s : String) : Except String Nat := do
  let mut n := 0
  let mut count := 0
  for c in s.toList do
    if c != '_' then
      match digit c with
      | none => throw s!"invalid digit '{c}'"
      | some d =>
        if d >= base then throw s!"digit '{c}' is invalid for base {base}"
        n := n*base+d
        count := count+1
  if count == 0 then throw "empty integer literal"
  return n

private def literal (s : String) : Except String Expr := do
  match s.splitOn "'" with
  | [v] =>
    let n ← digits 10 v
    if n >= 2^31 then throw "unsized decimal constants above 2^31-1 require an explicit width"
    return .lit n none
  | [w,v] =>
    let width ← if w == "" then pure none else do
      let n ← digits 10 w
      if n == 0 then throw "zero-width literal"
      pure (some n)
    let cs := v.toList
    let (signed_,cs) := match cs with
      | 's'::ds | 'S'::ds => (true,ds)
      | ds => (false,ds)
    match cs with
    | [] => throw "literal is missing its base and digits"
    | b::ds =>
      let base ← match b.toLower with
        | 'b' => pure 2 | 'o' => pure 8 | 'd' => pure 10 | 'h' => pure 16
        | _ => throw "unbased literals are unsupported; use an explicit base"
      let chars := ds.filter (· != '_')
      if chars.isEmpty then throw "empty integer literal"
      let unknown (c : Char) := ['x','z','?'].contains c.toLower
      -- Unlike unsized decimal integers, based literals retain the width of
      -- their written digits (with a minimum of 32). A signed decimal base
      -- requires space for a sign bit; binary/octal/hex sign is the top bit.
      let unsized := width.isNone
      let inferredWidth ← if base == 10 then do
          if chars.any unknown then pure 32
          else
            let n ← digits base (String.mk ds)
            pure (max 32 (Nat.log2 n + 1 + if signed_ then 1 else 0))
        else pure (max 32 (chars.length * (if base == 2 then 1 else if base == 8 then 3 else 4)))
      let width := some (width.getD inferredWidth)
      let result ← if chars.any unknown then do
        if base == 10 then
          if !chars.all unknown then throw "decimal unknown literal must contain only X/Z"
          pure (Expr.undef 0 0 width)
        else do
          let digitBits := if base == 2 then 1 else if base == 8 then 3 else 4
          let mut value := 0
          let mut mask := 0
          for c in chars do
            value := value*base
            mask := mask*base
            if !unknown c then
              let some d := digit c | throw s!"invalid literal digit {c}"
              if d >= base then throw s!"invalid base-{base} digit {c}"
              value := value+d
              mask := mask+base-1
          let used := chars.length*digitBits
          let n := width.getD 32
          if n > used && !unknown (chars.headD '0') then mask := mask + (2^n-2^used)
          pure (Expr.undef (value%2^n) (mask%2^n) width)
      else pure (Expr.lit (← digits base (String.mk ds)) width)
      return if signed_ || unsized then .signed signed_ result else result
  | _ => throw "malformed integer literal"

private def decodeString (raw : String) : Except String String := Id.run do
  let cs := (raw.toList.drop 1 |>.take (raw.length-2)).toArray
  let mut i := 0
  let mut out : Array Char := #[]
  while i < cs.size do
    let c := cs[i]!
    if c != '\\' then
      if c.toNat > 255 then return .error "only byte-valued string characters are supported"
      out := out.push c
      i := i+1
      continue
    i := i+1
    if i >= cs.size then return .error "trailing string escape"
    let e := cs[i]!
    if e >= '0' && e <= '7' then
      let mut value := 0
      let mut count := 0
      while i < cs.size && count < 3 && cs[i]! >= '0' && cs[i]! <= '7' do
        value := value*8 + cs[i]!.toNat-'0'.toNat
        i := i+1
        count := count+1
      if value > 255 then return .error "octal string escape exceeds one byte"
      out := out.push (Char.ofNat value)
      continue
    let decoded := match e with
      | 'n' => some '\n' | 'r' => some '\r' | 't' => some '\t'
      | '\\' => some '\\' | '"' => some '"'
      | _ => none
    match decoded with
    | some ch => out := out.push ch
    | none => return .error s!"unsupported string escape {e}"
    i := i+1
  return .ok (String.mk out.toList)

private def precedence (s : String) : Option Nat :=
  if s == "||" then some 2
  else if s == "&&" then some 3
  else if s == "|" then some 4
  else if ["^","~^","^~"].contains s then some 5
  else if s == "&" then some 6
  else if ["==","!="].contains s then some 7
  else if ["<","<=",">",">="].contains s then some 8
  else if ["<<",">>","<<<",">>>"].contains s then some 9
  else if ["+","-"].contains s then some 10
  else if ["*","/","%"].contains s then some 11
  else none

mutual
  private partial def expr (minPrec : Nat := 0) : Parser Expr := do
    tail (← parsePrefix) minPrec

  private partial def tail (lhs : Expr) (minPrec : Nat) : Parser Expr := do
    let op ← peek
    if op == "?" && minPrec <= 1 then
      let _ ← pop
      let yes ← expr
      expect ":"
      let no ← expr 1
      return ← tail (.mux lhs yes no) minPrec
    match precedence op with
    | some p =>
      if p >= minPrec then
        let _ ← pop
        let rhs ← expr (p+1)
        tail (.binary op lhs rhs) minPrec
      else return lhs
    | none => return lhs

  private partial def parsePrefix : Parser Expr := do
    let op ← peek
    if ["!","~","-","+","&","|","^","~&","~|","~^","^~"].contains op then
      let _ ← pop
      return .unary op (← expr 12)
    parsePostfix (← atom)

  private partial def parsePostfix (base : Expr) : Parser Expr := do
    if ← accept "[" then
      let first ← expr
      if let .ident n := base then
        if let some (rows,bits) := (← get).packedRows[n]? then
          expect "]"
          return ← parsePostfix (.call "<packed-read>" #[base,first,.lit rows none,.lit bits none])
      if ← accept ":" then
        let last ← expr
        expect "]"
        parsePostfix (.slice base first last)
      else if ["+:","-:"].contains (← peek) then
        let plus := (← pop) == "+:"
        let width ← expr
        expect "]"
        parsePostfix (.part base first width plus)
      else
        expect "]"
        parsePostfix (.index base first)
    else return base

  private partial def atom : Parser Expr := do
    let t ← peek
    if ← accept "(" then
      let e ← expr
      expect ")"
      return e
    if ← accept "{" then
      let first ← expr
      if ← accept "{" then
        let mut es := #[← expr]
        while ← accept "," do es := es.push (← expr)
        expect "}"
        expect "}"
        return .replicate first (if es.size == 1 then es[0]! else .concat es)
      else
        let mut es := #[first]
        while ← accept "," do es := es.push (← expr)
        expect "}"
        return .concat es
    if t.startsWith "\"" then
      let _ ← pop
      match decodeString t with
      | .ok value => return .stringLit value
      | .error e => fail e
    if (t.toList.headD '\x00').isDigit || t.startsWith "'" then
      let tok ← current
      let _ ← pop
      if t.endsWith "'" && t.length > 1 && (← peek) == "(" then
        let some w := ((t.dropRight 1).replace "_" "").toNat? | fail "invalid cast width"
        if w == 0 || w > 4096 then fail "invalid cast width"
        expect "("
        let body ← expr
        expect ")"
        return .call "<size-cast>" #[.lit w none,body]
      match literal t with
      | .ok v => return v
      | .error err => throw s!"{tok.line}:{tok.col}: {err}; literal '{t}'"
    let n ← name
    if ← accept "(" then
      let mut args := #[]
      if !(← accept ")") then
        args := args.push (← expr)
        while ← accept "," do args := args.push (← expr)
        expect ")"
      if n == "$signed" || n == "$unsigned" then
        if args.size != 1 then fail "signedness cast requires one argument"
        return .signed (n == "$signed") args[0]!
      return .call n args
    return .ident n
end

private def packedRange : Parser (Option (Expr × Expr)) := do
  if ← accept "[" then
    let hi ← expr
    expect ":"
    let lo ← expr
    expect "]"
    return some (hi,lo)
  return none

private def direction : Parser (Option Dir) := do
  if ← accept "input" then return some .input
  if ← accept "output" then return some .output
  if (← peek) == "inout" then fail "bidirectional ports are unsupported"
  return none

private def declQual : Parser (String × Bool × Option (Expr × Expr)) := do
  let mut k := "wire"
  if ["wire","reg","logic","integer","int","genvar"].contains (← peek) then k ← pop
  let mut sign := k == "integer" || k == "int" || k == "genvar"
  if ← accept "signed" then sign := true
  else if ← accept "unsigned" then sign := false
  let w ← packedRange
  let w := if w.isNone && ["integer","int","genvar"].contains k then
    some (Expr.lit 31 none, Expr.lit 0 none) else w
  return (k,sign,w)

private def rangeWidth (hi lo : Expr) : Expr :=
  .binary "+" (.binary "-" hi lo) (.lit 1 none)

private def parameterBindings : Parser (Array (String × Expr)) := do
  let mut ps := #[]
  let mut typ : Option Expr := none
  let mut sign := false
  let mut done_ := false
  while !done_ do
    if ["parameter","localparam"].contains (← peek) then
      let _ ← pop
      typ := none
      sign := false
    if ["wire","reg","logic","integer","int","signed","unsigned","["].contains (← peek) then
      let (kind,sg,wr) ← declQual
      sign := sg
      typ := wr.map (fun (h,l) => rangeWidth h l)
      if ["integer","int"].contains kind then typ := some (.lit 32 none)
    let n ← name
    expect "="
    let e ← expr
    let e := match typ with
      | some w => Expr.coerce w sign e
      | none => if sign then Expr.signed true e else e
    ps := ps.push (n,e)
    if !(← accept ",") then done_ := true
  return ps

private def parameterHeader : Parser (Array (String × Expr)) := do
  if !(← accept "#") then return #[]
  expect "("
  if ← accept ")" then return #[]
  let ps ← parameterBindings
  expect ")"
  return ps

private def ports : Parser (Array String × Array Item) := do
  expect "("
  let mut names := #[]
  let mut items := #[]
  let mut last : Option (Option Dir × String × Bool × Option (Expr × Expr)) := none
  if ← accept ")" then return (names,items)
  let mut done_ := false
  while !done_ do
    let d ← direction
    let config ← if d.isSome then do
      let (k,sg,w) ← declQual
      pure (d,k,sg,w)
    else match last with
      | some v => pure v
      | none => pure (none,"wire",false,none)
    let n ← name
    let unpacked ← packedRange
    let init ← if ← accept "=" then pure (some (← expr)) else pure none
    names := names.push n
    if config.1.isSome then
      items := items.push (.decl {name := n, dir := config.1, width := config.2.2.2, kind := config.2.1, signed := config.2.2.1, unpacked := unpacked, init := if config.2.1 == "wire" then none else init})
      if config.2.1 == "wire" then
        if let some e := init then items := items.push (.assign (.ident n) e)
      last := some config
    else if last.isSome then fail "cannot mix ANSI and non-ANSI port declarations"
    if ← accept "," then pure ()
    else
      expect ")"
      done_ := true
  return (names,items)

private def declarations : Parser (Array Item) := do
  let d ← direction
  let (k,sg,w) ← declQual
  let mut dims : Option (Nat × Nat) := none
  let mut flat := w
  if (← peek) == "[" then
    let some (.lit r _,.lit 0 _) := w | fail "expected descending constant packed outer range"
    let some (.lit b _,.lit 0 _) ← packedRange | fail "expected descending constant packed inner range"
    if k != "wire" || d.isSome || sg then fail "packed rows require unsigned internal nets"
    dims := some (r+1,b+1)
    flat := some (.lit ((r+1)*(b+1)-1) none,.lit 0 none)
  let mut result := #[]
  let mut done_ := false
  while !done_ do
    let n ← name
    let unpacked ← packedRange
    if let some shape := dims then
      if unpacked.isSome then fail "mixed array dimensions"
      modify fun s => {s with packedRows := s.packedRows.insert n shape}
    let init ← if ← accept "=" then pure (some (← expr)) else pure none
    let decl : Decl := {name := n,dir := d,width := flat,kind := k,signed := sg,unpacked := unpacked, init := if k == "wire" then none else init}
    result := result.push (.decl decl)
    if k == "wire" then
      if let some e := init then result := result.push (.assign (.ident n) e)
    if ← accept "," then pure ()
    else
      expect ";"
      done_ := true
  return result

private partial def lhs : Parser Expr := do
  if ← accept "{" then
    let mut es := #[← lhs]
    while ← accept "," do es := es.push (← lhs)
    expect "}"
    return .concat es
  let mut e := Expr.ident (← name)
  if let .ident n := e then
    if (← get).packedRows.contains n && (← peek) == "[" then fail "packed row writes unsupported"
  while ← accept "[" do
    let hi ← expr
    if ← accept ":" then
      let lo ← expr
      expect "]"
      e := .slice e hi lo
    else if ["+:","-:"].contains (← peek) then
      let plus := (← pop) == "+:"
      let width ← expr
      expect "]"
      e := .part e hi width plus
    else
      expect "]"
      e := .index e hi
  return e

private def loopHeader : Parser (String × Expr × Expr × Expr × Bool) := do
  expect "("
  let kind ← peek
  let isLocal := kind == "integer" || kind == "int"
  if ["genvar","integer","int"].contains kind then
    let _ ← pop
    pure ()
  let n ← name
  expect "="
  let first ← expr
  expect ";"
  let cond ← expr
  expect ";"
  let target ← name
  if target != n then fail "for-loop update must target its induction variable"
  let step ← if ← accept "=" then expr
    else if ← accept "++" then pure (.binary "+" (.ident n) (.lit 1 none))
    else if ← accept "--" then pure (.binary "-" (.ident n) (.lit 1 none))
    else if ← accept "+=" then pure (.binary "+" (.ident n) (← expr))
    else if ← accept "-=" then pure (.binary "-" (.ident n) (← expr))
    else fail "unsupported for-loop update"
  expect ")"
  return (n,first,cond,step,isLocal)

private def callArgs : Parser (Array Expr) := do
  if !(← accept "(") then return #[]
  if ← accept ")" then return #[]
  let mut es := #[← expr]
  while ← accept "," do es := es.push (← expr)
  expect ")"
  return es

private partial def statement : Parser Stmt := do
  let t ← peek
  if ← accept "<full_case>" then
    let s ← statement
    match s with
    | .caseOf .. => return .fullCase s
    | .fullCase .. => return s
    | _ => fail "full_case attribute requires a case statement"
  if ← accept ";" then return .skip
  if ← accept "begin" then
    if ← accept ":" then let _ ← name; pure ()
    let mut ss := #[]
    while (← peek) != "end" do
      if (← peek) == "<eof>" then fail "unterminated begin/end block"
      ss := ss.push (← statement)
    expect "end"
    return .block ss
  if ← accept "if" then
    expect "("
    let c ← expr
    expect ")"
    let yes ← statement
    let no ← if ← accept "else" then statement else pure .skip
    return .branch c yes no
  if ← accept "for" then
    let (n,first,cond,step,isLocal) ← loopHeader
    return .forLoop n first cond step (← statement) isLocal
  if ← accept "repeat" then
    expect "("
    let count ← expr
    expect ")"
    return .repeat count (← statement)
  if ← accept "case" then
    expect "("
    let selector ← expr
    expect ")"
    let mut arms := #[]
    let mut default_ := none
    while (← peek) != "endcase" do
      if (← peek) == "<eof>" then fail "unterminated case statement"
      if ← accept "default" then
        if default_.isSome then fail "duplicate default case"
        let _ ← accept ":"
        default_ := some (← statement)
      else
        let mut labels := #[← expr]
        while ← accept "," do labels := labels.push (← expr)
        expect ":"
        arms := arms.push (labels,← statement)
    expect "endcase"
    return .caseOf selector arms default_
  if ["casez","casex","while","forever","initial","wait","fork","force","release","assign","deassign","return"].contains t then
    fail s!"unsupported procedural construct '{t}'"
  let l ← lhs
  if (← peek) == ";" || (← peek) == "(" then
    let .ident n := l | fail "task call must use an identifier"
    let args ← callArgs
    expect ";"
    return .call n args
  let nb ← if ← accept "<=" then pure true
    else do expect "="; pure false
  let r ← expr
  expect ";"
  return .assign l r nb

private def process (flavour : String) : Parser Item := do
  if flavour == "always_comb" then return .process none (← statement)
  expect "@"
  if ← accept "*" then
    if flavour == "always_ff" then fail "always_ff requires a posedge clock"
    return .process none (← statement)
  expect "("
  if ← accept "*" then
    expect ")"
    if flavour == "always_ff" then fail "always_ff requires a posedge clock"
    return .process none (← statement)
  if (← peek) == "negedge" then fail "negative-edge clocks are unsupported"
  expect "posedge"
  let clk ← name
  let mut reset : Option (String × Bool) := none
  if ["or",","].contains (← peek) then
    let _ ← pop
    let high ← if ← accept "posedge" then pure true
      else do expect "negedge"; pure false
    reset := some (← name,high)
  expect ")"
  let body ← statement
  match reset with
  | none => return .process (some clk) body
  | some (r,h) => return .asyncProcess clk r h body

private def namedBindings : Parser (Array (String × Expr)) := do
  expect "("
  if ← accept ")" then return #[]
  let mut bs := #[]
  let mut done_ := false
  while !done_ do
    expect "."
    let n ← name
    expect "("
    if (← peek) == ")" then fail "unconnected named ports are unsupported"
    let e ← expr
    expect ")"
    bs := bs.push (n,e)
    if ← accept "," then pure ()
    else
      expect ")"
      done_ := true
  return bs

private def subroutine (isFunction : Bool) : Parser Item := do
  let _ ← accept "automatic"
  let (kind,sg,wr) ← if isFunction then declQual else pure ("wire",false,none)
  let _ := kind
  let n ← name
  let mut ds : Array Decl := #[]
  if (← peek) == "(" then
    let (_,items) ← ports
    for i in items do
      if let .decl d := i then ds := ds.push d
  expect ";"
  let mut ss := #[]
  let stop := if isFunction then "endfunction" else "endtask"
  while (← peek) != stop do
    if (← peek) == "<eof>" then fail s!"unterminated {stop}"
    if ["input","output","wire","reg","logic","integer","int"].contains (← peek) then
      let items ← declarations
      for i in items do
        match i with
        | .decl d => ds := ds.push d
        | .assign l r => ss := ss.push (.assign l r false)
        | _ => fail "unsupported function local declaration"
    else ss := ss.push (← statement)
  expect stop
  if isFunction then return .func n wr sg ds (.block ss)
  else return .task n ds (.block ss)

mutual
  private partial def generateBranch : Parser (Array Item) := do
    if ← accept "begin" then
      let label ← if ← accept ":" then name else pure ""
      let mut items := #[]
      while (← peek) != "end" do
        if (← peek) == "<eof>" then fail "unterminated generate block"
        items := items ++ (← moduleItem)
      expect "end"
      return #[.genBlock label items]
    moduleItem

  private partial def moduleItem : Parser (Array Item) := do
    let t ← peek
    if ← accept ";" then return #[]
    if ["input","output","inout","wire","logic","reg","signed","unsigned","integer","int","genvar"].contains t then
      return ← declarations
    if t == "parameter" || t == "localparam" then
      let ps ← parameterBindings
      expect ";"
      return ps.map fun (n,e) => .param n e
    if ← accept "assign" then
      let mut items := #[]
      let mut done_ := false
      while !done_ do
        let l ← lhs
        expect "="
        items := items.push (.assign l (← expr))
        if ← accept "," then pure ()
        else expect ";"; done_ := true
      return items
    if ["always","always_comb","always_ff"].contains t then
      let _ ← pop
      return #[← process t]
    if ← accept "initial" then return #[.initial (← statement)]
    if ← accept "function" then return #[← subroutine true]
    if ← accept "task" then return #[← subroutine false]
    if ← accept "generate" then
      let mut items := #[]
      while (← peek) != "endgenerate" do
        if (← peek) == "<eof>" then fail "unterminated generate region"
        items := items ++ (← moduleItem)
      expect "endgenerate"
      return items
    if ← accept "if" then
      expect "("
      let cond ← expr
      expect ")"
      let yes ← generateBranch
      let no ← if ← accept "else" then generateBranch else pure #[]
      return #[.genIf cond yes no]
    if ← accept "for" then
      let (n,first,cond,step,_) ← loopHeader
      return #[.genFor n first cond step (← generateBranch)]
    if (← peek) == "begin" then return ← generateBranch
    if reserved.contains t then fail s!"unsupported module item '{t}'"
    let mod ← name
    let ps ← if ← accept "#" then namedBindings else pure #[]
    let inst ← name
    let bs ← namedBindings
    expect ";"
    return #[.inst mod inst ps bs]
end

private def moduleDecl : Parser Module := do
  modify fun s => {s with packedRows := {}}
  expect "module"
  let n ← name
  let ps ← parameterHeader
  let (ns,decls) ← if (← peek) == "(" then ports else pure (#[],#[])
  expect ";"
  let mut items := decls
  while (← peek) != "endmodule" do
    if (← peek) == "<eof>" then fail "unterminated module"
    items := items ++ (← moduleItem)
  expect "endmodule"
  if ← accept ":" then
    let endName ← name
    if endName != n then fail "endmodule label does not match module name"
  return ⟨n,ps,ns,items⟩

private def modules : Parser (Array Module) := do
  let mut ms := #[]
  while (← peek) != "<eof>" do ms := ms.push (← moduleDecl)
  if ms.isEmpty then fail "no module declarations"
  return ms

/-- Parse the supported RTL subset. This function does not call any external tool. -/
def parse (source : String) : Except String (Array Module) := do
  let ts ← tokenize source
  return (← modules.run {tokens := ts}).1

end LeanEDA.RTL
