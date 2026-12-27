import LeanEDA.Frontend
import LeanEDA.NameIndexV62
import LeanEDA.BalancedReadV62

/-! Lean-native elaboration, static unrolling, finite-memory lowering and ordered
    procedural semantics. Unsupported or ambiguous cases are explicit errors. -/
namespace LeanEDA.Elab
open LeanEDA.RTL

structure Signal where
  name : String
  width : Nat
  dir : Option RTL.Dir := none
  kind : String := "wire"
  signed : Bool := false
  init : Option Nat := none
  deriving Repr, Inhabited
structure Equation where
  name : String
  rhs : RTL.Expr
  clock : Option String := none
  asyncReset : Option (String × Bool × Nat) := none
  deriving Repr, Inhabited
structure MemoryInfo where
  name : String
  width : Nat
  low : Nat
  depth : Nat
  words : Array String
  deriving Repr, Inhabited
structure Design where
  name : String
  signals : Array Signal
  equations : Array Equation
  memories : Array MemoryInfo := #[]
  warnings : Array String := #[]
  deriving Repr, Inhabited
structure Options where
  undefZero : Bool := false
  allowInit : Bool := false
  maxUnroll : Nat := 1024
  trace : Bool := false
  /-- V62 indexes keep first-match semantics; false retains the linear lookup path. -/
  indexedNames : Bool := true
  /-- Balanced reads are restricted to unsigned, zero-based, fully safe memories. -/
  balancedMemoryReads : Bool := true
  deriving Repr, Inhabited

private def getBinding (xs : Array (String × α)) (n : String) : Option α :=
  (xs.find? fun p => p.1 == n).map Prod.snd
private def putBinding (xs : Array (String × α)) (n : String) (v : α) : Array (String × α) :=
  (xs.filter fun p => p.1 != n).push (n,v)
private def dedup (ns : Array String) : Array String :=
  (ns.foldl (fun (state : Array String × Std.HashSet String) n =>
    if state.2.contains n then state else (state.1.push n,state.2.insert n)) (#[],{})).1
private def checkDistinct (names : Array String) (what : String) : Except String Unit := do
  let mut seen : Std.HashSet String := {}
  for n in names do
    if seen.contains n then throw s!"duplicate {what}: {n}"
    seen := seen.insert n
private def boundedWidth (w : Nat) : Except String Nat := do
  if w == 0 || w > 4096 then throw s!"width {w} outside 1..4096"
  return w
private def lit (n : Nat) : Expr := .lit n (some 32)
private def one : Expr := .lit 1 (some 1)
private def zero : Expr := .lit 0 (some 1)

partial def constSigned : Expr → Bool
  | .signed s _ => s
  | .coerce _ s _ => s
  | .lit _ none => true
  | .unary op a => if ["!","&","|","^","~&","~|","~^","^~"].contains op then false else constSigned a
  | .binary op a b =>
    if ["==","!=","<","<=",">",">=","&&","||"].contains op then false
    else if ["<<",">>","<<<",">>>"].contains op then constSigned a
    else constSigned a && constSigned b
  | .mux _ a b => constSigned a && constSigned b
  | .call "$signed" _ => true
  | .call "$clog2" _ => true
  | .call "<size-cast>" args => constSigned args[1]!
  | _ => false
private def signedValue (w v : Nat) : Int :=
  if v < 2^(w-1) then Int.ofNat v else Int.ofNat v - Int.ofNat (2^w)
private def extendValue (v old new : Nat) (s : Bool) : Nat :=
  if new <= old then v % 2^new
  else if s && v >= 2^(old-1) then v + 2^new - 2^old else v
private def intModulo (x : Int) (w : Nat) : Nat := (x % Int.ofNat (2^w)).toNat

mutual
  partial def constWidth (e : Expr) : Except String Nat := do
    match e with
    | .ident n => throw s!"nonconstant identifier '{n}'"
    | .cast w _ => boundedWidth w
    | .coerce w _ _ => boundedWidth (← constEval w)
    | .signed _ a => constWidth a
    | .lit v none => boundedWidth (max 32 (Nat.log2 v+2))
    | .lit _ (some w) => boundedWidth w
    | .undef _ _ w => boundedWidth (w.getD 32)
    | .stringLit s => boundedWidth (max 1 (s.length*8))
    | .call n args =>
      if n == "<size-cast>" then return ← boundedWidth (← constEval args[0]!)
      if n == "$clog2" || n == "$bits" then return 32
      if (n == "$signed" || n == "$unsigned") && args.size == 1 then constWidth args[0]!
      else throw s!"nonconstant/unknown function '{n}'"
    | .unary op a =>
      if ["!","&","|","^","~&","~|","~^","^~"].contains op then return 1
      constWidth a
    | .binary op a b =>
      if ["==","!=","<","<=",">",">=","&&","||"].contains op then return 1
      if ["<<",">>","<<<",">>>"].contains op then constWidth a
      else return max (← constWidth a) (← constWidth b)
    | .mux _ a b => return max (← constWidth a) (← constWidth b)
    | .concat es =>
      let mut w := 0
      for a in es do w := w + (← constWidth a)
      boundedWidth w
    | .replicate n a => boundedWidth ((← constEval n) * (← constWidth a))
    | .index _ _ => return 1
    | .slice _ hi lo =>
      let h ← constEval hi; let l ← constEval lo
      if h < l then throw "ascending constant slice unsupported"
      boundedWidth (h-l+1)
    | .part _ _ w _ => boundedWidth (← constEval w)

  partial def constEval (e : Expr) : Except String Nat := do
    constAt e (← constWidth e) false

  private partial def constAt (e : Expr) (contextWidth : Nat) (forceUnsigned : Bool) : Except String Nat := do
    let own ← constWidth e
    let w ← boundedWidth (max own contextWidth)
    let signed_ := constSigned e && !forceUnsigned
    let modulus := 2^w
    match e with
    | .ident n => throw s!"nonconstant identifier '{n}'"
    | .undef .. => throw "undefined bits are not allowed in constant elaboration"
    | .stringLit s =>
      return s.toList.foldl (fun n c => (n*256+c.toNat)%modulus) 0
    | .lit v explicit =>
      let ow := explicit.getD own
      return extendValue (v % 2^ow) ow w signed_
    | .signed sg a =>
      let aw ← constWidth a
      return extendValue (← constEval a) aw w (sg && !forceUnsigned)
    | .cast n a =>
      return extendValue ((← constAt a n false) % 2^n) n w false
    | .coerce n sg a =>
      let nw ← boundedWidth (← constEval n)
      let v := (← constAt a nw false) % 2^nw
      return extendValue v nw w (sg && !forceUnsigned)
    | .call name args =>
      if name == "<size-cast>" then
        return ← constAt (.coerce args[0]! (constSigned args[1]!) args[1]!) w forceUnsigned
      if args.size != 1 then throw s!"constant function '{name}' needs one argument"
      if name == "$bits" then return (← constWidth args[0]!) % modulus
      if name == "$clog2" then
        let v ← constEval args[0]!
        return if v <= 1 then 0 else Nat.log2 (v-1)+1
      if name == "$signed" || name == "$unsigned" then
        constAt (.signed (name == "$signed") args[0]!) w forceUnsigned
      else throw s!"unknown constant function '{name}'"
    | .unary op a =>
      if ["!","&","|","^","~&","~|","~^","^~"].contains op then
        let v ← constEval a; let aw ← constWidth a
        if op == "!" then return if v == 0 then 1 else 0
        let mut r := 0
        if op == "&" || op == "~&" then r := if v == 2^aw-1 then 1 else 0
        else if op == "|" || op == "~|" then r := if v != 0 then 1 else 0
        else for i in [:aw] do r := (r+(v/2^i)%2)%2
        return if ["~&","~|","~^","^~"].contains op then 1-r else r
      let v ← constAt a w (!signed_)
      if op == "+" then return v
      if op == "-" then return (modulus-v)%modulus
      if op == "~" then return modulus-1-v
      throw s!"unsupported constant unary operator '{op}'"
    | .binary op a b =>
      if ["&&","||"].contains op then
        let x ← constEval a; let y ← constEval b
        return if op == "&&" then (if x != 0 && y != 0 then 1 else 0) else (if x != 0 || y != 0 then 1 else 0)
      if ["==","!=","<","<=",">",">="].contains op then
        let ow := max (← constWidth a) (← constWidth b)
        let sg := constSigned a && constSigned b
        let x ← constAt a ow (!sg); let y ← constAt b ow (!sg)
        let ix := if sg then signedValue ow x else Int.ofNat x
        let iy := if sg then signedValue ow y else Int.ofNat y
        let r := match op with
          | "==" => ix == iy | "!=" => ix != iy | "<" => ix < iy
          | "<=" => ix <= iy | ">" => ix > iy | _ => ix >= iy
        return if r then 1 else 0
      let x ← constAt a w (!signed_)
      if ["<<",">>","<<<",">>>"].contains op then
        let y ← constEval b
        if y > 4096 then return if op == ">>>" && signed_ && x >= 2^(w-1) then modulus-1 else 0
        if op == "<<" || op == "<<<" then return (x*2^y)%modulus
        if op == ">>>" && signed_ then return intModulo (signedValue w x / Int.ofNat (2^y)) w
        return x/2^y
      let y ← constAt b w (!signed_)
      if op == "+" then return (x+y)%modulus
      if op == "-" then return (x+modulus-y)%modulus
      if op == "*" then return (x*y)%modulus
      if op == "/" || op == "%" then
        if y == 0 then throw "division by zero in constant expression"
        if signed_ then
          let ix := signedValue w x; let iy := signedValue w y
          return intModulo (if op == "/" then ix.tdiv iy else ix.tmod iy) w
        return if op == "/" then x/y else x%y
      if op == "&" then return Nat.land x y
      if op == "|" then return Nat.lor x y
      if op == "^" then return Nat.xor x y
      if op == "~^" || op == "^~" then return modulus-1-Nat.xor x y
      throw s!"unsupported constant binary operator '{op}'"
    | .mux c a b =>
      if (← constEval c) != 0 then constAt a w (!signed_) else constAt b w (!signed_)
    | .concat es =>
      let mut v := 0
      for a in es do v := v*2^(← constWidth a)+(← constEval a)
      return v
    | .replicate n a =>
      let count ← constEval n; let aw ← constWidth a
      let _ ← boundedWidth (count*aw)
      let v ← constEval a; let mut r := 0
      for _ in [:count] do r := r*2^aw+v
      return r
    | .index a ix =>
      let i ← constEval ix
      if i >= (← constWidth a) then throw "out-of-range constant bit selection"
      return ((← constEval a)/2^i)%2
    | .slice a hi lo =>
      let h ← constEval hi; let l ← constEval lo
      if h < l || h >= (← constWidth a) then throw "invalid constant part selection"
      return ((← constEval a)/2^l)%2^(h-l+1)
    | .part a start size plus =>
      let n ← constEval size; let st ← constEval start
      let lo := if plus then st else st+1-n
      if !plus && st+1 < n then throw "negative indexed part select"
      constAt (.slice a (lit (lo+n-1)) (lit lo)) w forceUnsigned
end

private partial def subst (env : Array (String × Expr)) : Expr → Expr
  | .ident n => (getBinding env n).getD (.ident n)
  | .cast w a => .cast w (subst env a)
  | .coerce w s a => .coerce (subst env w) s (subst env a)
  | .signed s a => .signed s (subst env a)
  | .unary op a => .unary op (subst env a)
  | .binary op a b => .binary op (subst env a) (subst env b)
  | .mux c a b => .mux (subst env c) (subst env a) (subst env b)
  | .concat es => .concat (es.map (subst env))
  | .replicate n a => .replicate (subst env n) (subst env a)
  | .index a i => .index (subst env a) (subst env i)
  | .slice a h l => .slice (subst env a) (subst env h) (subst env l)
  | .part a st w p => .part (subst env a) (subst env st) (subst env w) p
  | .call n args => .call n (args.map (subst env))
  | e => e
private def evaluatedLiteral (e : Expr) : Except String Expr := do
  let w ← constWidth e; let v ← constEval e
  return if constSigned e then .signed true (.lit v (some w)) else .lit v (some w)

private partial def substStmt (env : Array (String × Expr)) : Stmt → Stmt
  | .assign l r nb => .assign (subst env l) (subst env r) nb
  | .block ss => .block (ss.map (substStmt env))
  | .branch c a b => .branch (subst env c) (substStmt env a) (substStmt env b)
  | .caseOf e arms def_ => .caseOf (subst env e) (arms.map fun (es,s) => (es.map (subst env),substStmt env s)) (def_.map (substStmt env))
  | .forLoop n st c step b local_ =>
    let loopEnv := if local_ then env.filter (fun binding => binding.1 != n) else env
    .forLoop n (subst loopEnv st) (subst loopEnv c) (subst loopEnv step) (substStmt loopEnv b) local_
  | .repeat n b => .repeat (subst env n) (substStmt env b)
  | .call n args => .call n (args.map (subst env))
  | .fullCase s => .fullCase (substStmt env s)
  | .skip => .skip

private def substDecl (env : Array (String × Expr)) (d : Decl) : Decl :=
  {d with width := d.width.map (fun (a,b) => (subst env a,subst env b)), unpacked := d.unpacked.map (fun (a,b) => (subst env a,subst env b)), init := d.init.map (subst env)}

private partial def substItem (env : Array (String × Expr)) : Item → Item
  | .decl d => .decl { (substDecl env d) with name := match getBinding env d.name with | some (.ident n) => n | _ => d.name }
  | .assign l r => .assign (subst env l) (subst env r)
  | .process c s => .process (c.map fun n => match getBinding env n with | some (.ident v) => v | _ => n) (substStmt env s)
  | .asyncProcess c r h s => .asyncProcess
      (match getBinding env c with | some (.ident v) => v | _ => c)
      (match getBinding env r with | some (.ident v) => v | _ => r) h (substStmt env s)
  | .param n e => .param n (subst env e)
  | .inst m n ps cs => .inst m (match getBinding env n with | some (.ident v) => v | _ => n) (ps.map fun (k,e) => (k,subst env e)) (cs.map fun (k,e) => (k,subst env e))
  | .genBlock n xs => .genBlock n (xs.map (substItem env))
  | .genIf c a b => .genIf (subst env c) (a.map (substItem env)) (b.map (substItem env))
  | .genFor n st c step xs => .genFor n (subst env st) (subst env c) (subst env step) (xs.map (substItem env))
  | .initial s => .initial (substStmt env s)
  | .func n w sg ds s => .func n (w.map fun (a,b) => (subst env a,subst env b)) sg (ds.map (substDecl env)) (substStmt env s)
  | .task n ds s => .task n (ds.map (substDecl env)) (substStmt env s)

private partial def expandItems (opts : Options) (initialEnv : Array (String × Expr))
    (items : Array Item) (scopeId : String := "") : Except String (Array Item × Array (String × Expr)) := do
  let mut env := initialEnv
  let mut out := #[]
  let mut id := 0
  for item in items do
    id := id+1
    match item with
    | .param n e =>
      if (getBinding env n).isSome then throw s!"duplicate parameter/localparam '{n}'"
      env := env.push (n,← evaluatedLiteral (subst env e))
    | .genIf c a b =>
      let selected := if (← constEval (subst env c)) != 0 then a else b
      let (xs,_) ← expandItems opts env selected s!"{scopeId}g{id}"
      out := out ++ xs
    | .genFor n start condition step body =>
      let mut v ← constEval (subst env start)
      let mut active := true
      for iteration in [:opts.maxUnroll+1] do
        let loopEnv := putBinding env n (.signed true (lit v))
        if (← constEval (subst loopEnv condition)) == 0 then active := false; break
        if iteration == opts.maxUnroll then throw "generate loop exceeded static unroll limit"
        let label := s!"{scopeId}gen{id}_{iteration}."
        let xs := body.map (substItem loopEnv)
        let locals := xs.foldl (fun acc item => match item with | .decl d => acc.push (d.name,Expr.ident (label++d.name)) | .inst _ n .. => acc.push (n,Expr.ident (label++n)) | _ => acc) #[]
        let (expanded,_) ← expandItems opts loopEnv (xs.map (substItem locals)) label
        out := out ++ expanded
        v ← constEval (subst loopEnv step)
      if active then throw "generate loop did not terminate"
    | .genBlock name body =>
      let label := if name == "" then s!"{scopeId}gen{id}." else s!"{scopeId}{name}."
      let locals := body.foldl (fun acc item => match item with | .decl d => acc.push (d.name,Expr.ident (label++d.name)) | .inst _ n .. => acc.push (n,Expr.ident (label++n)) | _ => acc) #[]
      let (expanded,_) ← expandItems opts env (body.map (substItem locals)) label
      out := out ++ expanded
    | .decl d =>
      if d.kind != "genvar" then out := out.push (.decl (substDecl env d))
    | item => out := out.push (substItem env item)
  return (out,env)

structure Scope where
  path : String := ""
  signals : Array Signal := #[]
  memories : Array MemoryInfo := #[]
  signalIndex : Option (NameIndexV62.Index signals Signal.name) := none
  memoryIndex : Option (NameIndexV62.Index memories MemoryInfo.name) := none
  functions : Array Item := #[]
  tasks : Array Item := #[]
  readOnly : Array String := #[]
  opts : Options := {}
  deriving Inhabited
private def fullNameReference (scope : Scope) (name : String) : String :=
  if scope.signals.any (·.name == name) || scope.memories.any (·.name == name) then name else scope.path++name
private def signalEntry (scope : Scope) (name : String) : Option Signal :=
  match scope.signalIndex with
  | none => scope.signals.find? (·.name == name)
  | some index => index.find name
private def memoryEntry (scope : Scope) (name : String) : Option MemoryInfo :=
  match scope.memoryIndex with
  | none => scope.memories.find? (·.name == name)
  | some index => index.find name
private theorem signalEntry_eq (scope : Scope) (name : String) :
    signalEntry scope name = scope.signals.find? (·.name == name) := by
  simp [signalEntry]; split <;> simp
private theorem memoryEntry_eq (scope : Scope) (name : String) :
    memoryEntry scope name = scope.memories.find? (·.name == name) := by
  simp [memoryEntry]; split <;> simp
private def fullName (scope : Scope) (name : String) : String :=
  if (signalEntry scope name).isSome || (memoryEntry scope name).isSome then name else scope.path++name
theorem fullName_reference_eq (scope : Scope) (name : String) :
    fullName scope name = fullNameReference scope name := by
  simp [fullName,fullNameReference,signalEntry_eq,memoryEntry_eq,NameIndexV62.find_isSome_eq_any]

/-- Every table replacement rebuilds its dependent first-match index. -/
def Scope.withTables (scope : Scope) (signals : Array Signal) (memories : Array MemoryInfo) : Scope :=
  {scope with
    signals := signals, memories := memories,
    signalIndex := if scope.opts.indexedNames then some (NameIndexV62.build signals Signal.name) else none,
    memoryIndex := if scope.opts.indexedNames then some (NameIndexV62.build memories MemoryInfo.name) else none}

private def findSignalReference (scope : Scope) (name : String) : Except String Signal :=
  match scope.signals.find? (·.name == fullNameReference scope name) with
  | some s => .ok s
  | none => .error s!"unknown signal '{scope.path++name}'"
private def findMemoryReference (scope : Scope) (name : String) : Option MemoryInfo :=
  scope.memories.find? (·.name == fullNameReference scope name)

/-- Resolve the invariant name once per lookup. Placing `fullName` inside the
search predicate repeats its own linear signal scan for every element. On a
flat scalar netlist that made many lookups cubic in the number of signals.
This exact local memoization changes neither first-match order nor diagnostics.
It has no mutable cache or scope invalidation assumptions. -/
private def findSignal (scope : Scope) (name : String) : Except String Signal :=
  let resolved := fullName scope name
  match signalEntry scope resolved with
  | some s => .ok s
  | none => .error s!"unknown signal '{scope.path++name}'"

private def findMemory (scope : Scope) (name : String) : Option MemoryInfo :=
  let resolved := fullName scope name
  memoryEntry scope resolved

theorem findSignal_reference_eq (scope : Scope) (name : String) :
    findSignal scope name = findSignalReference scope name := by
  simp [findSignal,findSignalReference,signalEntry_eq,fullName_reference_eq]

theorem findMemory_reference_eq (scope : Scope) (name : String) :
    findMemory scope name = findMemoryReference scope name := by
  simp [findMemory,findMemoryReference,memoryEntry_eq,fullName_reference_eq]

private def signalSignedReference (scope : Scope) (name : String) : Bool :=
  (scope.signals.find? (·.name == fullNameReference scope name)).map (·.signed) |>.getD false

private def signalSigned (scope : Scope) (name : String) : Bool :=
  let resolved := fullName scope name
  (signalEntry scope resolved).map (·.signed) |>.getD false

theorem signalSigned_reference_eq (scope : Scope) (name : String) :
    signalSigned scope name = signalSignedReference scope name := by
  simp [signalSigned,signalSignedReference,signalEntry_eq,fullName_reference_eq]

private partial def expressionWidth (scope : Scope) (e : Expr) : Except String Nat := do
  match e with
  | .ident n => return (← findSignal scope n).width
  | .cast w _ => boundedWidth w
  | .coerce w _ _ => boundedWidth (← constEval w)
  | .signed _ a => expressionWidth scope a
  | .lit v w => boundedWidth (w.getD (max 32 (Nat.log2 v+2)))
  | .undef _ _ w => boundedWidth (w.getD 32)
  | .stringLit s => boundedWidth (max 1 (s.length*8))
  | .call n args =>
    if n == "<size-cast>" then return ← boundedWidth (← constEval args[0]!)
    if n == "<packed-read>" then return ← boundedWidth (← constEval args[3]!)
    if n == "$signed" || n == "$unsigned" then
      if args.size != 1 then throw s!"'{n}' requires one argument"
      expressionWidth scope args[0]!
    else if n == "$bits" || n == "$clog2" then return 32
    else
      let some (.func _ width _ _ _) := scope.functions.find? (fun f => match f with | .func k .. => k == n | _ => false) | throw s!"unknown function '{n}'"
      match width with
      | none => return 1
      | some (hi,lo) =>
        let h ← constEval hi; let l ← constEval lo
        if h < l then throw "ascending function return range unsupported"
        boundedWidth (h-l+1)
  | .unary op a =>
    if ["!","&","|","^","~&","~|","~^","^~"].contains op then return 1
    expressionWidth scope a
  | .binary op a b =>
    if ["==","!=","<","<=",">",">=","&&","||"].contains op then return 1
    if ["<<",">>","<<<",">>>"].contains op then expressionWidth scope a
    else return max (← expressionWidth scope a) (← expressionWidth scope b)
  | .mux _ a b => return max (← expressionWidth scope a) (← expressionWidth scope b)
  | .concat es =>
    let mut w := 0
    for a in es do w := w+(← expressionWidth scope a)
    boundedWidth w
  | .replicate n a => boundedWidth ((← constEval n)*(← expressionWidth scope a))
  | .index (.ident n) _ =>
    if let some m := findMemory scope n then return m.width else return 1
  | .index _ _ => return 1
  | .slice _ hi lo =>
    let h ← constEval hi; let l ← constEval lo
    if h < l then throw "ascending part select unsupported"
    boundedWidth (h-l+1)
  | .part _ _ w _ => boundedWidth (← constEval w)

/-- Slice concatenations structurally so completely overwritten uninitialized
    fragments do not survive complete partial assignments. -/
private partial def selectBits (scope : Scope) (e : Expr) (lo width : Nat) : Except String Expr := do
  let total ← expressionWidth scope e
  if lo == 0 && width == total then return e
  if lo+width > total then throw "out-of-range constant slice"
  match e with
  | .signed _ body => return ← selectBits scope body lo width
  | .cast n (.concat xs) =>
    if (← expressionWidth scope (.concat xs)) == n then return ← selectBits scope (.concat xs) lo width
  | .coerce n _ (.concat xs) =>
    if (← expressionWidth scope (.concat xs)) == (← constEval n) then return ← selectBits scope (.concat xs) lo width
  | _ => pure ()
  if let .concat es := e then
    let mut pieces := #[]
    let mut offset := 0
    for part in es.reverse do
      let pw ← expressionWidth scope part
      let start := max lo offset
      let stop := min (lo+width) (offset+pw)
      if stop > start then pieces := pieces.push (← selectBits scope part (start-offset) (stop-start))
      offset := offset+pw
    if pieces.size == 1 then return pieces[0]!
    return .concat pieces.reverse
  if let .slice body _ oldLo := e then
    return .slice body (lit ((← constEval oldLo)+lo+width-1)) (lit ((← constEval oldLo)+lo))
  return .slice e (lit (lo+width-1)) (lit lo)

private partial def taskIsEmpty : Stmt → Bool
  | .skip => true
  | .block ss => ss.all taskIsEmpty
  | .fullCase s => taskIsEmpty s
  | _ => false

structure ProcState where
  values : Std.HashMap String Expr := {}
  blocking : Std.HashMap String Expr := {}
  coverage : Std.HashMap String Nat := {}
  deriving Inhabited
structure WritePiece where
  name : String
  guard : Expr := one
  offset : Expr := lit 0
  width : Nat
  sourceOffset : Nat := 0
  deriving Inhabited

private partial def lhsWidth (scope : Scope) (e : Expr) : Except String Nat := do
  match e with
  | .ident n => return (← findSignal scope n).width
  | .index (.ident n) _ =>
    if let some m := findMemory scope n then return m.width else return 1
  | .index _ _ => return 1
  | .slice _ hi lo =>
    let h ← constEval hi; let l ← constEval lo
    if h < l then throw "ascending lvalue slice"
    return h-l+1
  | .part _ _ w _ => boundedWidth (← constEval w)
  | .concat es =>
    let mut n := 0
    for x in es do n := n+(← lhsWidth scope x)
    return n
  | _ => throw "invalid lvalue"

private partial def writePieces (scope : Scope) (e : Expr) (sourceOffset : Nat := 0) : Except String (Array WritePiece) := do
  match e with
  | .ident n =>
    let s ← findSignal scope n
    return #[{name := s.name,width := s.width,sourceOffset := sourceOffset}]
  | .index (.ident n) ix =>
    if let some m := findMemory scope n then
      match constEval ix with
      | .ok i =>
        if i < m.low || i >= m.low+m.depth then throw s!"memory write index {i} outside '{m.name}'"
        return #[{name := m.words[i-m.low]!,width := m.width,sourceOffset := sourceOffset}]
      | .error _ =>
        return (Array.range m.depth).map fun i =>
          {name := m.words[i]!,width := m.width,sourceOffset := sourceOffset,
           guard := Expr.binary "==" ix (.signed true (lit (m.low+i)))}
    else
      let s ← findSignal scope n
      let offset ← match constEval ix with
        | .ok i => do
          if i >= s.width then throw "out-of-range lvalue bit index"
          pure ix
        | .error _ => do
          let iw ← boundedWidth (max 33 ((← expressionWidth scope ix)+1))
          pure (Expr.coerce (lit iw) true ix)
      return #[{name := s.name,width := 1,offset := offset,sourceOffset := sourceOffset}]
  | .slice a hi lo =>
    let h ← constEval hi; let l ← constEval lo
    let aw ← lhsWidth scope a
    if h < l || h >= aw then throw "out-of-range lvalue part select"
    let xs ← writePieces scope a sourceOffset
    return xs.map fun p => {p with width := h-l+1,offset := Expr.binary "+" p.offset (lit l)}
  | .part a start size plus =>
    let n ← boundedWidth (← constEval size)
    let xs ← writePieces scope a sourceOffset
    match constEval start with
    | .ok value =>
      if !plus && value+1 < n then throw "negative constant lvalue indexed part select"
      let lo := if plus then value else value+1-n
      return xs.map fun p => {p with width := n,offset := Expr.binary "+" p.offset (lit lo)}
    | .error _ =>
      -- Individual bit enables preserve the in-range portion when an indexed
      -- write crosses either end of the packed vector. A wider signed index
      -- avoids unsigned underflow in a downward select near bit zero.
      let iw ← boundedWidth (max 33 ((← expressionWidth scope start)+13))
      let c := fun value => Expr.signed true (.lit value (some iw))
      let base := Expr.coerce (lit iw) true start
      let lo := if plus then base else Expr.binary "-" (.binary "+" base (c 1)) (c n)
      let mut pieces := #[]
      for p in xs do
        for bit in [:n] do
          pieces := pieces.push {p with width := 1,sourceOffset := p.sourceOffset+bit,offset := Expr.binary "+" p.offset (.binary "+" lo (c bit))}
      return pieces
  | .concat es =>
    let mut offset := sourceOffset
    let mut xs := #[]
    for a in es.reverse do
      xs := xs ++ (← writePieces scope a offset)
      offset := offset+(← lhsWidth scope a)
    return xs
  | _ => throw "unsupported lvalue shape"

private partial def stmtTargets (scope : Scope) (s : Stmt) : Except String (Array String) := do
  match s with
  | .skip | .call .. => return #[]
  | .fullCase s => stmtTargets scope s
  | .assign l _ _ => return dedup ((← writePieces scope l).map (·.name))
  | .block ss =>
    let mut out := #[]
    for s in ss do out := out ++ (← stmtTargets scope s)
    return dedup out
  | .branch _ a b => return dedup ((← stmtTargets scope a) ++ (← stmtTargets scope b))
  | .caseOf _ arms def_ =>
    let mut out := #[]
    for (_,b) in arms do out := out ++ (← stmtTargets scope b)
    if let some d := def_ then out := out ++ (← stmtTargets scope d)
    return dedup out
  | _ => throw "loop was not statically expanded"

private partial def targetsByKind (scope : Scope) (nba : Bool) (s : Stmt) : Except String (Array String) := do
  match s with
  | .fullCase s => targetsByKind scope nba s
  | .assign l _ nb => if nb == nba then return (← writePieces scope l).map (·.name) else return #[]
  | .block ss =>
    let mut out := #[]
    for s in ss do out := out ++ (← targetsByKind scope nba s)
    return dedup out
  | .branch _ a b => return dedup ((← targetsByKind scope nba a) ++ (← targetsByKind scope nba b))
  | .caseOf _ arms def_ =>
    let mut out := #[]
    for (_,b) in arms do out := out ++ (← targetsByKind scope nba b)
    if let some d := def_ then out := out ++ (← targetsByKind scope nba d)
    return dedup out
  | _ => return #[]
private def blockingTargets (scope : Scope) := targetsByKind scope false
private def nonblockingTargets (scope : Scope) := targetsByKind scope true

private partial def readExpr (scope : Scope) (seq_ : Bool) (targets blocking : Array String)
    (state : ProcState) (e : Expr) : Except String Expr := do
  match e with
  | .ident n =>
    if seq_ then
      if let some value := state.blocking[n]? then
        return .signed (← findSignal scope n).signed value
      return e
    if targets.contains n then
      let w := (← findSignal scope n).width
      if (state.coverage[n]?).getD 0 != 2^w-1 then
        throw s!"combinational target '{n}' read before definite assignment"
      return .signed (← findSignal scope n).signed ((state.values[n]?).getD e)
    return e
  | .cast w a => return .cast w (← readExpr scope seq_ targets blocking state a)
  | .coerce w sg a => return .coerce w sg (← readExpr scope seq_ targets blocking state a)
  | .signed sg a => return .signed sg (← readExpr scope seq_ targets blocking state a)
  | .unary op a => return .unary op (← readExpr scope seq_ targets blocking state a)
  | .binary op a b => return .binary op (← readExpr scope seq_ targets blocking state a) (← readExpr scope seq_ targets blocking state b)
  | .mux c a b => return .mux (← readExpr scope seq_ targets blocking state c) (← readExpr scope seq_ targets blocking state a) (← readExpr scope seq_ targets blocking state b)
  | .concat es => return .concat (← es.mapM (readExpr scope seq_ targets blocking state))
  | .replicate n a => return .replicate n (← readExpr scope seq_ targets blocking state a)
  | .index a i => return .index (← readExpr scope seq_ targets blocking state a) (← readExpr scope seq_ targets blocking state i)
  | .slice a h l => return .slice (← readExpr scope seq_ targets blocking state a) h l
  | .part a st w p => return .part (← readExpr scope seq_ targets blocking state a) (← readExpr scope seq_ targets blocking state st) w p
  | _ => return e

private def muxExpr (c a b : Expr) : Expr :=
  if a == b then a else match constEval c with | .ok n => if n == 0 then b else a | _ => .mux c a b

private def mergeStates (scope : Scope) (targets blocking : Array String) (c : Expr) (a b : ProcState) : ProcState := Id.run do
  if let .ok v := constEval c then return if v == 0 then b else a
  let mut out : ProcState := {}
  for n in targets do
    let x := (a.values[n]?).getD (.ident n)
    let y := (b.values[n]?).getD (.ident n)
    let w := ((signalEntry scope n).map (·.width)).getD 1
    out := {out with values := NameIndexV62.replace out.values n (.cast w (muxExpr c x y))}
    out := {out with coverage := NameIndexV62.replace out.coverage n (Nat.land ((a.coverage[n]?).getD 0) ((b.coverage[n]?).getD 0))}
  for n in blocking do
    let x := a.blocking[n]?; let y := b.blocking[n]?
    if x.isSome || y.isSome then
      let w := ((signalEntry scope n).map (·.width)).getD 1
      out := {out with blocking := NameIndexV62.replace out.blocking n (.cast w (muxExpr c (x.getD (.ident n)) (y.getD (.ident n))))}
  return out

private def overwrite (scope : Scope) (old rhs : Expr) (total width : Nat) (offset : Expr) : Except String Expr := do
  match constEval offset with
  | .ok lo =>
    if lo+width > total then throw "lvalue write extends outside destination"
    if lo == 0 && width == total then return rhs
    let mut pieces := #[]
    if lo+width < total then pieces := pieces.push (← selectBits scope old (lo+width) (total-lo-width))
    pieces := pieces.push rhs
    if lo > 0 then pieces := pieces.push (← selectBits scope old 0 lo)
    return .concat pieces
  | .error _ =>
    let mask := Expr.binary "<<" (.lit (2^width-1) (some total)) offset
    let data := Expr.binary "<<" (.cast total rhs) offset
    return .binary "|" (.binary "&" old (.unary "~" mask)) (.binary "&" data mask)

private partial def expressionSigned (scope : Scope) : Expr → Bool
  | .call "<size-cast>" args => expressionSigned scope args[1]!
  | .ident n => signalSigned scope n
  | .signed sg _ | .coerce _ sg _ => sg
  | .lit _ none => true
  | .unary op a => if ["!","&","|","^","~&","~|","~^","^~"].contains op then false else expressionSigned scope a
  | .binary op a b =>
    if ["==","!=","<","<=",">",">=","&&","||"].contains op then false
    else if ["<<",">>","<<<",">>>"].contains op then expressionSigned scope a
    else expressionSigned scope a && expressionSigned scope b
  | .mux _ a b => expressionSigned scope a && expressionSigned scope b
  | _ => false

private def caseIsExhaustive (scope : Scope) (selector : Expr) (arms : Array (Array Expr × Stmt)) : Bool := Id.run do
  let (base,outer,sg) := match selector with
    | .cast n (.binary "|" body contextZero) => (body,n,constSigned contextZero)
    | .cast n body => (body,n,expressionSigned scope body)
    | e => (e,(expressionWidth scope e).toOption.getD 4096,expressionSigned scope e)
  -- Only self-determined leaves/selections have a domain bounded by their
  -- source width. An arithmetic selector can grow in the label context.
  let fixed := match base with
    | .ident .. | .index .. | .slice .. | .part .. | .cast .. | .coerce ..
      | .concat .. | .replicate .. | .signed .. | .lit .. => true
    | _ => false
  if !fixed then return false
  let own := (expressionWidth scope base).toOption.getD 4096
  if own > 10 then return false
  let labels := arms.foldl (fun a arm => a ++ arm.1.filterMap (fun e => (constEval e).toOption)) #[]
  return (Array.range (2^own)).all fun value =>
    labels.contains (extendValue value own outer sg)

private partial def execStmt (scope : Scope) (seq_ : Bool) (targets blocking : Array String)
    (state : ProcState) (s : Stmt) : Except String ProcState := do
  match s with
  | .skip => return state
  | .block ss =>
    let mut st := state
    for i in [:ss.size] do
      if scope.opts.trace && ss.size > 30 then dbg_trace s!"elaborate block statement {i+1}/{ss.size}"
      st ← execStmt scope seq_ targets blocking st ss[i]!
    return st
  | .assign lhs rhs nb =>
    let width ← lhsWidth scope lhs
    let rhs ← readExpr scope seq_ targets blocking state rhs
    let rhs := Expr.cast width rhs
    let pieces ← writePieces scope lhs
    let mut st := state
    for p in pieces do
      let d ← findSignal scope p.name
      let selected ← selectBits scope rhs p.sourceOffset p.width
      let offset ← readExpr scope seq_ targets blocking state p.offset
      let guard ← readExpr scope seq_ targets blocking state p.guard
      let old := (st.values[p.name]?).getD (.ident p.name)
      let value ← overwrite scope old selected d.width p.width offset
      let value := muxExpr guard value old
      st := {st with values := NameIndexV62.replace st.values p.name value}
      if !nb then st := {st with blocking := NameIndexV62.replace st.blocking p.name value}
      if let .ok lo := constEval offset then
        if let .ok gv := constEval guard then
          if gv != 0 then
            st := {st with coverage := NameIndexV62.replace st.coverage p.name (Nat.lor ((st.coverage[p.name]?).getD 0) ((2^p.width-1)*2^lo))}
    return st
  | .branch c a b =>
    let condition ← readExpr scope seq_ targets blocking state c
    match constEval condition with
    | .ok n => execStmt scope seq_ targets blocking state (if n == 0 then b else a)
    | _ => return mergeStates scope targets blocking condition (← execStmt scope seq_ targets blocking state a) (← execStmt scope seq_ targets blocking state b)
  | .caseOf sel arms default_ =>
    let selector ← readExpr scope seq_ targets blocking state sel
    let complete := default_.isNone && caseIsExhaustive scope sel arms && !arms.isEmpty
    let fallback ← match default_ with
      | some d => execStmt scope seq_ targets blocking state d
      | none => if complete then execStmt scope seq_ targets blocking state arms[arms.size-1]!.2 else pure state
    let mut result := fallback
    let checked := if complete then arms.pop else arms
    for (labels,body) in checked.reverse do
      let mut condition := zero
      for label in labels do
        condition := .binary "||" condition (.binary "==" selector (← readExpr scope seq_ targets blocking state label))
      result := mergeStates scope targets blocking condition (← execStmt scope seq_ targets blocking state body) result
    return result
  | _ => throw "internal error: unexpanded process construct"

mutual
private partial def normalExpr (scope : Scope) (e : Expr) : Except String Expr := do
  -- Runtime expression arithmetic is folded only after assignment/operand
  -- context is known by synthesis. Folding a narrow constant subtree here
  -- would discard carries that a wider enclosing context must preserve.
  match e with
  | .ident name => return .ident (← findSignal scope name).name
  | .cast w a => return .cast w (← normalExpr scope a)
  | .coerce w s a => return .coerce (lit (← constEval w)) s (← normalExpr scope a)
  | .signed s a => return .signed s (← normalExpr scope a)
  | .lit .. | .undef .. => return e
  | .stringLit _ => evaluatedLiteral e
  | .unary op a => return .unary op (← normalExpr scope a)
  | .binary op a b => return .binary op (← normalExpr scope a) (← normalExpr scope b)
  | .mux c a b =>
    match constEval c with
    | .ok n =>
      let w := max (← expressionWidth scope a) (← expressionWidth scope b)
      let sg := expressionSigned scope a && expressionSigned scope b
      let contextZero := if sg then Expr.signed true (.lit 0 (some w)) else Expr.lit 0 (some w)
      return .binary "|" (← normalExpr scope (if n == 0 then b else a)) contextZero
    | .error _ => return .mux (← normalExpr scope c) (← normalExpr scope a) (← normalExpr scope b)
  | .concat es => return .concat (← es.mapM (normalExpr scope))
  | .replicate n a => return .replicate (lit (← constEval n)) (← normalExpr scope a)
  | .index (.ident name) index =>
    if let some mem := findMemory scope name then
      let ix ← normalExpr scope index
      match constEval ix with
      | .ok i =>
        if i < mem.low || i >= mem.low+mem.depth then throw s!"memory '{mem.name}' index {i} out of range"
        return .ident mem.words[i-mem.low]!
      | .error _ =>
        let iw ← expressionWidth scope ix
        let safe := mem.low == 0 && 2^iw <= mem.depth && !expressionSigned scope ix
        if !safe && !scope.opts.undefZero then throw s!"memory '{mem.name}' dynamic read may be out of range; --undef-zero is required for explicit undefined-read refinement"
        -- For identifier addresses, comparison-context widening preserves the
        -- same unsigned address value. Arithmetic expressions retain the
        -- reference path because the old comparison can widen their operands.
        let fixedAddress := match ix with | .ident _ => true | _ => false
        if scope.opts.balancedMemoryReads && safe && mem.depth == 2^iw && fixedAddress then
          return (BalancedReadV62.certify mem.words iw).emit ix
        let mut result := if safe then Expr.ident mem.words[mem.depth-1]! else Expr.undef 0 0 (some mem.width)
        let stop := if safe then mem.depth-1 else mem.depth
        for i in (List.range stop).reverse do
          result := .mux (.binary "==" ix (.signed true (lit (mem.low+i)))) (.ident mem.words[i]!) result
        return result
    else return .index (← normalExpr scope (.ident name)) (← normalExpr scope index)
  | .index a i => return .index (← normalExpr scope a) (← normalExpr scope i)
  | .slice a hi lo => return .slice (← normalExpr scope a) (lit (← constEval hi)) (lit (← constEval lo))
  | .part a st w p => return .part (← normalExpr scope a) (← normalExpr scope st) (lit (← constEval w)) p
  | .call name args =>
    if name == "<size-cast>" then
      return .coerce args[0]! (expressionSigned scope args[1]!) (← normalExpr scope args[1]!)
    if name == "<packed-read>" then
      let base ← normalExpr scope args[0]!
      let ix ← normalExpr scope args[1]!
      let rows ← constEval args[2]!
      let bits ← constEval args[3]!
      let row := fun i : Nat => Expr.slice base (lit ((i+1)*bits-1)) (lit (i*bits))
      if let .ok i := constEval ix then
        if i >= rows then throw "packed row index out of bounds"
        return row i
      let iw ← expressionWidth scope args[1]!
      if expressionSigned scope args[1]! || 2^iw > rows then throw "unbounded packed row index"
      let mut choices := (Array.range (2^iw)).map row
      for bit in [:iw] do
        let prev := choices
        choices := (Array.range (prev.size/2)).map fun j =>
          Expr.mux (.index ix (lit bit)) prev[2*j+1]! prev[2*j]!
      return choices[0]!
    if name == "$signed" || name == "$unsigned" then
      if args.size != 1 then throw s!"'{name}' requires one argument"
      return .signed (name == "$signed") (← normalExpr scope args[0]!)
    if name == "$bits" then
      if args.size != 1 then throw "$bits requires one argument"
      return lit (← expressionWidth scope args[0]!)
    if name == "$clog2" then return ← evaluatedLiteral e
    let some (.func _ width sign ds body) := scope.functions.find? (fun f => match f with | .func n .. => n == name | _ => false) | throw s!"unknown function '{name}'"
    let inputs := ds.filter (·.dir == some .input)
    if args.size != inputs.size then throw s!"function '{name}' argument count mismatch"
    let mut bindings := #[]
    for i in [:args.size] do
      let d := inputs[i]!
      let w ← declWidth d
      bindings := bindings.push (d.name,Expr.coerce (lit w) d.signed (← normalExpr scope args[i]!))
    let fw ← match width with
      | none => pure 1
      | some (h,l) => do boundedWidth ((← constEval h)-(← constEval l)+1)
    let resultName := s!"{scope.path}$function${name}"
    let renamed := putBinding bindings name (.ident resultName)
    let localSignals ← (ds.filter (·.dir.isNone)).mapM fun d => do
      return {name := scope.path++"$function$"++name++"$"++d.name,width := ← declWidth d,kind := "reg",signed := d.signed : Signal}
    let renamed := localSignals.foldl (fun e s => e.push ((s.name.splitOn "$" ).getLast!,Expr.ident s.name)) renamed
    let resultSignal : Signal := {name := resultName,width := fw,kind := "reg",signed := sign}
    let inner := {(scope.withTables ((scope.signals ++ localSignals).push resultSignal) scope.memories) with functions := scope.functions.filter (fun f => match f with | .func n .. => n != name | _ => true)}
    let normalized ← normalizeStmt inner (substStmt renamed body)
    let qs ← makeProcess inner none normalized
    for q in qs do
      if q.name != resultName && !(localSignals.any (·.name == q.name)) then
        throw s!"function '{name}' writes nonlocal variable '{q.name}'; only pure functions are supported"
    let some q := qs.find? (·.name == resultName) | throw s!"function '{name}' does not assign its result"
    let all := qs.map fun q => (q.name,q.rhs)
    return .signed sign (.cast fw (subst (all.filter (fun p => p.1 != resultName)) q.rhs))

private partial def normalizeLhs (scope : Scope) : Expr → Except String Expr
  | .ident name => do
    if (findMemory scope name).isSome then throw "whole-memory assignment unsupported"
    return .ident (← findSignal scope name).name
  | .index (.ident name) i => do
    let name ← match findMemory scope name with
      | some mem => pure mem.name
      | none => pure (← findSignal scope name).name
    return .index (.ident name) (← normalExpr scope i)
  | .index a i => do return .index (← normalizeLhs scope a) (← normalExpr scope i)
  | .slice a h l => do return .slice (← normalizeLhs scope a) (lit (← constEval h)) (lit (← constEval l))
  | .part a st w p => do return .part (← normalizeLhs scope a) (← normalExpr scope st) (lit (← constEval w)) p
  | .concat es => do return .concat (← es.mapM (normalizeLhs scope))
  | _ => do throw "invalid assignment lvalue"

private partial def normalizeStmt (scope : Scope) (s : Stmt) : Except String Stmt := do
  match s with
  | .skip => return .skip
  | .fullCase source =>
    let normalized ← normalizeStmt scope source
    let .caseOf selector arms default_ := normalized | throw "full_case attribute requires a case statement"
    if default_.isSome || caseIsExhaustive scope selector arms then return normalized
    if !scope.opts.undefZero then throw "uncovered full_case branches require --undef-zero and the source full_case assumption"
    let targets ← stmtTargets scope normalized
    let nba ← nonblockingTargets scope normalized
    let fallback ← targets.mapM fun n => do
      return Stmt.assign (.ident n) (.undef 0 0 (some (← findSignal scope n).width)) (nba.contains n)
    return .caseOf selector arms (some (.block fallback))
  | .assign l r nb => return .assign (← normalizeLhs scope l) (← normalExpr scope r) nb
  | .block ss => return .block (← ss.mapM (normalizeStmt scope))
  | .branch c a b =>
    match constEval c with
    | .ok n => normalizeStmt scope (if n == 0 then b else a)
    | .error _ => return .branch (← normalExpr scope c) (← normalizeStmt scope a) (← normalizeStmt scope b)
  | .caseOf e arms default_ =>
    let mut w ← expressionWidth scope e
    for (labels,_) in arms do
      for label in labels do w := max w (← expressionWidth scope label)
    let mut signed_ := expressionSigned scope e
    for (labels,_) in arms do
      for label in labels do signed_ := signed_ && expressionSigned scope label
    let contextZero := if signed_ then Expr.signed true (.lit 0 (some w)) else Expr.lit 0 (some w)
    -- OR with a common-width zero conveys context into arithmetic without the
    -- self-determined truncation boundary imposed by $signed/$unsigned.
    let se := Expr.cast w (.binary "|" (← normalExpr scope e) contextZero)
    let as_ ← arms.mapM fun (labels,stmt) => do
      return ((← labels.mapM fun l => return Expr.cast w (.binary "|" (← normalExpr scope l) contextZero)),← normalizeStmt scope stmt)
    return .caseOf se as_ (← default_.mapM (normalizeStmt scope))
  | .forLoop n start cond step body local_ =>
    let counter ← if local_ then pure none else do
      let signal ← findSignal scope n
      if (signal.kind != "integer" && signal.kind != "int") || signal.width != 32 || !signal.signed then
        throw s!"procedural loop counter '{n}' must be a declared 32-bit signed integer/int"
      pure (some signal.name)
    let mut v ← constEval (.coerce (lit 32) true start)
    let mut out := #[]
    let mut active := true
    for iteration in [:scope.opts.maxUnroll+1] do
      let env := #[(n,Expr.signed true (lit v))]
      if (← constEval (subst env cond)) == 0 then active := false; break
      if iteration == scope.opts.maxUnroll then throw "procedural loop exceeded static unroll limit"
      if let some name := counter then
        out := out.push (.assign (.ident name) (.signed true (lit v)) false)
      let expandedBody ← normalizeStmt scope (substStmt env body)
      if let some name := counter then
        if (← stmtTargets scope expandedBody).contains name then
          throw s!"procedural loop body modifies induction variable '{n}'"
      out := out.push expandedBody
      v ← constEval (.coerce (lit 32) true (subst env step))
    if active then throw "procedural loop failed to terminate"
    if let some name := counter then
      out := out.push (.assign (.ident name) (.signed true (lit v)) false)
    return .block out
  | .repeat count body =>
    let n ← constEval count
    if n > scope.opts.maxUnroll then throw "repeat loop exceeds unroll limit"
    let b ← normalizeStmt scope body
    return .block (Array.replicate n b)
  | .call n args =>
    if ["$display","$write","$finish","$stop","$fatal","$error","$warning","$info"].contains n then return .skip
    let some (.task _ ds body) := scope.tasks.find? (fun t => match t with | .task name .. => name == n | _ => false) | throw s!"unknown task '{n}'"
    if taskIsEmpty body then return .skip
    if ds.any (·.dir == some .output) then throw "tasks with output/inout arguments are not supported"
    if args.size != ds.size then throw s!"task '{n}' argument count mismatch"
    let mut env := #[]
    for i in [:args.size] do env := env.push (ds[i]!.name,args[i]!)
    normalizeStmt {scope with tasks := scope.tasks.filter fun t => match t with | .task name .. => name != n | _ => true} (substStmt env body)

private partial def makeProcess (scope : Scope) (clock : Option String) (stmt : Stmt) : Except String (Array Equation) := do
  let s := stmt
  let targets ← stmtTargets scope s
  let blocking ← blockingTargets scope s
  let nonblocking ← nonblockingTargets scope s
  if !clock.isSome && !nonblocking.isEmpty then throw "combinational processes require blocking assignments"
  for n in blocking do
    if nonblocking.contains n then throw s!"mixed blocking and nonblocking assignments to '{n}' are unsupported"
  for n in targets do
    let d ← findSignal scope n
    if d.dir == some .input || scope.readOnly.contains n then throw s!"cannot drive input '{n}'"
    if d.kind != "reg" && d.kind != "logic" && d.kind != "integer" && d.kind != "int" then throw s!"procedural destination '{n}' is not a variable"
  let mut initial : ProcState := {}
  for n in targets do
    let d ← findSignal scope n
    let e := if clock.isSome then Expr.ident n else Expr.undef 0 0 (some d.width)
    initial := {initial with values := NameIndexV62.replace initial.values n e}
    initial := {initial with coverage := NameIndexV62.replace initial.coverage n (if clock.isSome then 2^d.width-1 else 0)}
  let result ← execStmt scope clock.isSome targets blocking initial s
  let mut qs := #[]
  for n in targets do
    let d ← findSignal scope n
    if !clock.isSome && (result.coverage[n]?).getD 0 != 2^d.width-1 then
      throw s!"incomplete combinational assignment to '{n}'; inferred latches are unsupported"
    let some e := result.values[n]? | throw "missing process value"
    qs := qs.push {name := n,rhs := e,clock := clock}
  return qs

private partial def declWidth (d : Decl) : Except String Nat := do
  match d.width with
  | none => return if d.kind == "integer" || d.kind == "int" then 32 else 1
  | some (h,l) =>
    let hi ← constEval h; let lo ← constEval l
    if lo != 0 then throw s!"'{d.name}': packed ranges currently require a zero lower bound"
    if hi >= 4096 then throw s!"'{d.name}': width exceeds 4096"
    return hi+1
end

private def checkPortWrite (scope : Scope) (lhs : Expr) : Except String Unit := do
  for p in (← writePieces scope lhs) do
    if (← findSignal scope p.name).dir == some .input || scope.readOnly.contains p.name then throw s!"cannot drive input '{p.name}'"

/-- Ordered output plus a certified index. Appends do not rescan prior drivers. -/
private structure EquationBuilder where
  items : Array Equation := #[]
  index : NameIndexV62.Index items Equation.name := NameIndexV62.build items Equation.name

private def addEquation (qs : EquationBuilder) (q : Equation) : Except String EquationBuilder := do
  if (qs.index.find q.name).isSome then throw s!"multiple drivers for '{q.name}'"
  return {items := qs.items.push q, index := qs.index.push q}

private structure DeclBuilder where
  items : Array Decl := #[]
  index : NameIndexV62.Index items Decl.name := NameIndexV62.build items Decl.name

private def mergeDecl (decls : DeclBuilder) (d : Decl) : Except String DeclBuilder := do
  match decls.index.find d.name with
  | none => return {items := decls.items.push d,index := decls.index.push d}
  | some old =>
    if old.dir.isSome && d.dir.isSome then throw s!"duplicate port declaration '{d.name}'"
    if old.dir.isNone && d.dir.isNone then throw s!"duplicate declaration '{d.name}'"
    if (← declWidth old) != (← declWidth d) || old.signed != d.signed || old.unpacked != d.unpacked then throw s!"incompatible redeclaration '{d.name}'"
    -- Verilog's split port/variable declaration updates its original position.
    -- This uncommon path rebuilds the certified table; normal appends are O(1)
    -- expected time and retain the source declaration order.
    let some i := decls.items.findIdx? (·.name == d.name) | throw "internal declaration index mismatch"
    let items := decls.items.set! i {old with dir := old.dir.or d.dir, kind := (if d.kind == "reg" || d.kind == "logic" then d.kind else old.kind), init := old.init.or d.init}
    return {items := items,index := NameIndexV62.build items Decl.name}

private partial def simulationCalls : Stmt → Array String
  | .call n _ => if n.startsWith "$" then #[n] else #[]
  | .block ss => ss.foldl (fun a s => a ++ simulationCalls s) #[]
  | .branch _ a b => simulationCalls a ++ simulationCalls b
  | .caseOf _ arms def_ => arms.foldl (fun a (_,s) => a ++ simulationCalls s) #[] ++ (def_.map simulationCalls).getD #[]
  | .forLoop _ _ _ _ b _ | .repeat _ b | .fullCase b => simulationCalls b
  | _ => #[]

private partial def hasFullCase : Stmt → Bool
  | .fullCase _ => true
  | .block ss => ss.any hasFullCase
  | .branch _ a b => hasFullCase a || hasFullCase b
  | .caseOf _ arms def_ => arms.any (fun arm => hasFullCase arm.2) || (def_.map hasFullCase).getD false
  | .forLoop _ _ _ _ b _ | .repeat _ b => hasFullCase b
  | _ => false

private partial def flatten (opts : Options) (mods : Array Module) (modName path : String)
    (overrides : Array (String × Expr)) (isTop : Bool) (stack : Array String) : Except String Design := do
  if stack.contains modName then throw s!"recursive module instantiation of '{modName}'"
  if stack.size >= 64 then throw "module hierarchy exceeds 64 levels"
  let some m := mods.find? (·.name == modName) | throw s!"unknown module '{modName}'"
  checkDistinct (m.params.map Prod.fst) "parameter"
  checkDistinct (overrides.map Prod.fst) "parameter override"
  for (n,_) in overrides do
    if !(m.params.any (·.1 == n)) then throw s!"unknown or non-header parameter override '{n}'"
  let mut params := #[]
  for (n,default_) in m.params do
    let default_ := subst params default_
    let chosen := match getBinding overrides n with
      | none => default_
      | some value => match default_ with
        | .coerce w s _ => .coerce w s value
        | _ => value
    params := params.push (n,← evaluatedLiteral chosen)
  let (items,_) ← expandItems opts params m.items
  let mut decls : DeclBuilder := {}
  for item in items do
    if let .decl d := item then decls ← mergeDecl decls d
  checkDistinct m.ports "port"
  for p in m.ports do
    let some d := decls.index.find p | throw s!"undeclared port '{p}'"
    if d.dir.isNone then throw s!"port '{p}' lacks a direction"
  let mut signals := #[]
  let mut memories := #[]
  let mut warnings := #[]
  for d in decls.items do
    if d.dir.isSome && !m.ports.contains d.name then throw s!"port '{d.name}' absent from module header"
    let w ← declWidth d
    if let some (a,b) := d.unpacked then
      if d.dir.isSome then throw "unpacked array ports are not supported"
      let a ← constEval a; let b ← constEval b
      let low := min a b; let depth := max a b-low+1
      if depth > opts.maxUnroll then throw s!"memory '{d.name}' exceeds {opts.maxUnroll} entries"
      let words := (Array.range depth).map fun i => s!"{path}{d.name}$word{low+i}"
      memories := memories.push {name := path++d.name,width := w,low := low,depth := depth,words := words}
      for name in words do
        signals := signals.push {name := name,width := w,kind := d.kind,signed := d.signed}
    else
      let init ← d.init.mapM fun e => do
        if !opts.allowInit then throw s!"initial value on '{d.name}' requires --allow-init"
        constEval (.coerce (lit w) d.signed e)
      signals := signals.push {name := path++d.name,width := w,dir := (if isTop then d.dir else none), kind := d.kind,signed := d.signed,init := init}
  checkDistinct (signals.map (·.name)) "flattened signal"
  let scope : Scope := ({path := path,functions := items.filter (fun i => match i with | .func .. => true | _ => false), tasks := items.filter (fun i => match i with | .task .. => true | _ => false),readOnly := (decls.items.filter (·.dir == some .input)).map (fun d => path++d.name),opts := opts} : Scope).withTables signals memories
  let mut equations : EquationBuilder := {}
  let mut instanceNames : Std.HashSet String := {}
  let mut continuous : Array (Expr × Expr) := #[]
  for item in items do
    match item with
    | .decl _ | .param .. | .func .. | .task .. => pure ()
    | .assign l r =>
      let lhs ← normalizeLhs scope l
      checkPortWrite scope lhs
      continuous := continuous.push (lhs,← normalExpr scope r)
    | .process clock stmt =>
      if opts.trace then dbg_trace s!"elaborate {modName}: process {clock.getD "comb"} begin"
      let clock ← clock.mapM fun n => do
        let d ← findSignal scope n
        if d.width != 1 then throw s!"clock '{d.name}' must be one bit"
        pure d.name
      let body ← normalizeStmt scope stmt
      if opts.trace then dbg_trace s!"elaborate {modName}: normalized process"
      if opts.undefZero && hasFullCase stmt then
        warnings := warnings.push s!"source full_case assumption in {modName}: uncovered cases refined to undefined values under --undef-zero"
      for call in dedup (simulationCalls stmt) do warnings := warnings.push s!"ignored simulation-only task {call} in {modName}"
      for q in (← makeProcess scope clock body) do equations ← addEquation equations q
      if opts.trace then dbg_trace s!"elaborate {modName}: process done, {equations.items.size} equations"
    | .asyncProcess clock reset high stmt =>
      let clk ← findSignal scope clock; let rst ← findSignal scope reset
      if clk.width != 1 || rst.width != 1 then throw "asynchronous clock/reset must be one bit"
      let stmt := match stmt with | .block ss => if ss.size == 1 then ss[0]! else stmt | _ => stmt
      let .branch cond resetBody normalBody := stmt | throw "async reset process must start with if(reset) reset else normal"
      let cond ← normalExpr scope cond
      let expected := if high then Expr.ident rst.name else Expr.unary "!" (.ident rst.name)
      let expected2 := if high then Expr.ident rst.name else Expr.unary "~" (.ident rst.name)
      if cond != expected && cond != expected2 then throw "async reset branch condition does not match sensitivity polarity"
      let resetBody ← normalizeStmt scope resetBody
      let normalBody ← normalizeStmt scope normalBody
      let resets ← makeProcess scope (some clk.name) resetBody
      let normal ← makeProcess scope (some clk.name) normalBody
      if resets.size != normal.size then throw "async reset must cover exactly all assigned registers"
      for q in normal do
        let some r := resets.find? (·.name == q.name) | throw s!"missing async reset assignment '{q.name}'"
        let value ← constEval r.rhs
        equations ← addEquation equations {q with asyncReset := some (rst.name,high,value)}
    | .initial stmt =>
      let body ← normalizeStmt scope stmt
      if opts.trace then dbg_trace s!"elaborate {modName}: normalized process"
      if opts.undefZero && hasFullCase stmt then
        warnings := warnings.push s!"source full_case assumption in {modName}: uncovered cases refined to undefined values under --undef-zero"
      for call in dedup (simulationCalls stmt) do warnings := warnings.push s!"ignored initial simulation-only task {call} in {modName}"
      let targets ← stmtTargets scope body
      if !targets.isEmpty then
        if !opts.allowInit then throw "active register/memory initialization requires --allow-init"
        let qs ← makeProcess scope none body
        for q in qs do
          let value ← constEval q.rhs
          let some i := signals.findIdx? (·.name == q.name) | throw "initial target missing"
          if signals[i]!.init.isSome then throw "multiple initial values"
          signals := signals.set! i {signals[i]! with init := some value}
    | .inst child instName ps conns =>
      if instanceNames.contains instName then throw s!"duplicate instance '{instName}'"
      instanceNames := instanceNames.insert instName
      checkDistinct (ps.map Prod.fst) "instance parameter"
      checkDistinct (conns.map Prod.fst) "instance port"
      let childPath := path++instName++"."
      let childDesign ← flatten opts mods child childPath ps false (stack.push modName)
      let some childMod := mods.find? (·.name == child) | throw s!"unknown child '{child}'"
      for (name,_) in conns do
        if !childMod.ports.contains name then throw s!"unknown child port '{name}'"
      for port in childMod.ports do
        if (getBinding conns port).isNone then throw s!"missing child port '{port}'"
      for q in childDesign.equations do equations ← addEquation equations q
      signals := signals ++ childDesign.signals
      memories := memories ++ childDesign.memories
      warnings := warnings ++ childDesign.warnings
      for (port,actual) in conns do
        let direction : Option Dir := childMod.items.foldl (fun acc item => match item with
          | .decl d => if d.name == port && d.dir.isSome then d.dir else acc
          | _ => acc) none
        match direction with
        | some .input =>
          equations ← addEquation equations {name := childPath++port,rhs := ← normalExpr scope actual}
        | some .output =>
          let lhs ← normalizeLhs scope actual
          checkPortWrite scope lhs
          continuous := continuous.push (lhs,.ident (childPath++port))
        | none => throw s!"unknown child port direction '{port}'"
    | _ => throw "internal error: generate construct not expanded"
  -- Continuous assignments may drive disjoint slices of one net, but overlapping
  -- destinations and overlap with procedural drivers are rejected.
  let fullScope := scope.withTables signals memories
  let mut contState : ProcState := {}
  let mut targets := #[]
  for (lhs,_) in continuous do targets := targets ++ (← writePieces fullScope lhs).map (·.name)
  targets := dedup targets
  for n in targets do
    let w := (← findSignal fullScope n).width
    contState := {contState with values := NameIndexV62.replace contState.values n (.undef 0 0 (some w))}
    contState := {contState with coverage := NameIndexV62.replace contState.coverage n 0}
  for (lhs,rhs) in continuous do
    for piece in (← writePieces fullScope lhs) do
      let lo ← constEval piece.offset
      let mask := (2^piece.width-1)*2^lo
      if Nat.land ((contState.coverage[piece.name]?).getD 0) mask != 0 then throw s!"multiple continuous drivers for '{piece.name}'"
    -- Continuous RHSs are simultaneous: never substitute another continuous driver.
    contState ← execStmt fullScope true targets #[] contState (.assign lhs rhs true)
  for n in targets do
    let d ← findSignal fullScope n
    if (contState.coverage[n]?).getD 0 != 2^d.width-1 then throw s!"partially undriven continuous signal '{n}'"
    equations ← addEquation equations {name := n,rhs := (contState.values[n]?).getD (.ident n)}
  for s in signals do
    if s.init.isSome then
      let some q := equations.index.find s.name | throw s!"initialized variable '{s.name}' has no clocked driver"
      if q.clock.isNone then throw s!"initial value on combinational variable '{s.name}' is unsupported"
  return {name := modName,signals := signals,equations := equations.items,memories := memories,warnings := dedup warnings}

def elaborate (modules : Array RTL.Module) (top : String)
    (overrides : Array (String × Nat) := #[]) (options : Options := {}) : Except String Design := do
  checkDistinct (modules.map (·.name)) "module"
  flatten options modules top "" (overrides.map fun (n,v) => (n,Expr.lit v none)) true #[]

end LeanEDA.Elab
