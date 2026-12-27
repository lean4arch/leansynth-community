import LeanEDA.Elaborate
import LeanEDA.Backend
import LeanEDA.WordIR
import LeanEDA.SourceSizing
import LeanEDA.WordConstEval
import LeanEDA.WordRange
import LeanEDA.SourceRange
import LeanEDA.ConstantRemainderV51

namespace LeanEDA.Synth
open LeanEDA.RTL LeanEDA.Elab LeanEDA.Backend

structure Options where
  undefZero : Bool := false
  /-- V51 unsigned constant remainder extension; legacy entry points retain off. -/
  remainderMode : String := "off"
  deriving Inhabited
structure Context where
  design : Design
  options : Options := {}
  builder : Builder := {}
  declarations : Std.HashMap String Signal := {}
  equations : Std.HashMap String Equation := {}
  values : Std.HashMap String Bus := {}
  visiting : Std.HashSet String := {}
  typeCache : Std.HashMap RTL.Expr WordIR.Ty := {}
  wordCache : Std.HashMap (RTL.Expr × Nat × Option Bool) WordIR.Word := {}
  words : Array WordIR.Word := #[]
  lowered : Std.HashMap Nat Bus := {}
  wordNodes : Nat := 0
  undefBits : Nat := 0
  sourceRanges : Option (SourceRange.Certified declarations equations) := none
  rangeCache : WordInputRange.Cache (SourceRange.optionalBounds sourceRanges) words :=
    WordInputRange.Cache.empty (SourceRange.optionalBounds sourceRanges) words
  deriving Inhabited
abbrev S := StateT Context (Except String)
def liftBuild (a : Build α) : S α := do
  let s ← get
  match a s.builder with
  | .error e => throw e
  | .ok (v,b) => set {s with builder := b}; return v

def decl (name : String) : S Signal := do
  match (← get).declarations[name]? with
  | some d => return d
  | none => throw s!"unknown signal '{name}'"
def fromExcept (e : Except String α) : S α := match e with
  | .ok a => pure a | .error e => throw e
def bounded (w : Nat) : S Nat := do
  if w == 0 || w > 4096 then throw s!"expression width {w} exceeds 1..4096"
  return w

/-- Kernel-visible literal and identifier cases for structural constant counts.
Literal widths retain the existing constant evaluator's bound and low-bit
truncation. General expressions keep its existing elaboration fallback. -/
def constNat (e : RTL.Expr) : Except String Nat :=
  match e with
  | .lit value explicit => do
    let width := explicit.getD (max 32 (Nat.log2 value + 2))
    if width == 0 || width > 4096 then
      throw s!"width {width} outside 1..4096"
    return value % 2^width
  | .ident name => .error s!"nonconstant identifier '{name}'"
  | _ => constEval e

/-- Literal conversion widths are directly kernel-visible. An explicitly sized
literal is truncated at its own width before the conversion width is bounded.
General width expressions retain the existing constant evaluator fallback. -/
def castWidth (e : RTL.Expr) : S Nat :=
  match e with
  | .lit n none => bounded n
  | .lit value (some literalWidth) => do
    bounded (← fromExcept (constNat (.lit value (some literalWidth))))
  | _ => do bounded (← fromExcept (constEval e))

/-- Left-to-right type accumulation for a flat concatenation. -/
def inferConcatWith (recur : RTL.Expr → S WordIR.Ty) : List RTL.Expr → Nat → S Nat
  | [], width => pure width
  | e :: rest, width => do
    let ty ← recur e
    inferConcatWith recur rest (width + ty.width)

/-- The exact ordered Word concatenation used by concatenation and repetition. -/
def concatWord (hi lo : WordIR.Word) : WordIR.Word :=
  ⟨hi.width + lo.width, false, .concat hi.expr lo.expr⟩

/-- Normalize each remaining concatenation member at its own width. -/
def normalizeConcatTailWith
    (recur : RTL.Expr → Nat → Option Bool → S WordIR.Word) :
    List RTL.Expr → WordIR.Word → S WordIR.Word
  | [], result => pure result
  | e :: rest, result => do
    let word ← recur e 0 none
    normalizeConcatTailWith recur rest (concatWord result word)

/-- Append `base` exactly `count` times to the initial accumulator. -/
def repeatWordFrom (base result : WordIR.Word) : Nat → WordIR.Word
  | 0 => result
  | count + 1 => repeatWordFrom base (concatWord result base) count

/-- Bound source-expression recursion independently of word lowering and graph allocation. -/
def defaultNormalizeFuel : Nat := 4096

def inferRawWith (recur : RTL.Expr → S WordIR.Ty) : RTL.Expr → S WordIR.Ty
  | .ident n => do let d ← decl n; return ⟨d.width,d.signed⟩
  | .cast w _ => return ⟨w,false⟩
  | .coerce w sign _ => return ⟨← castWidth w,sign⟩
  | .signed sign a => return {(← recur a) with signed := sign}
  | .lit v w => return ⟨w.getD (max 32 (Nat.log2 v + 2)),w.isNone⟩
  | .undef _ _ w => return ⟨w.getD 32,false⟩
  | .unary op a =>
    if ["!","&","|","^","~&","~|","~^","^~"].contains op then return ⟨1,false⟩
    else recur a
  | .binary op a b => do
    if ["==","!=","<",">","<=",">=","&&","||"].contains op then return ⟨1,false⟩
    if ["<<",">>","<<<",">>>"].contains op then return ← recur a
    let a ← recur a; let b ← recur b
    return ⟨max a.width b.width,a.signed && b.signed⟩
  | .mux _ a b => do
    let a ← recur a; let b ← recur b
    return ⟨max a.width b.width,a.signed && b.signed⟩
  | .concat xs => do
    let w ← inferConcatWith recur xs.toList 0
    return ⟨w,false⟩
  | .replicate n a => return ⟨(← fromExcept (constNat n))*(← recur a).width,false⟩
  | .index _ _ => return ⟨1,false⟩
  | .slice a hi lo => do
    let h ← fromExcept (constNat hi); let l ← fromExcept (constNat lo)
    if h < l || h >= (← recur a).width then throw "reversed or out-of-bounds part select"
    return ⟨h-l+1,false⟩
  | .part _ _ w _ => return ⟨← fromExcept (constNat w),false⟩
  | .call _ _ => return ⟨32,false⟩
  | .stringLit s => return ⟨max 8 (8*s.length),false⟩

/-- Actual type inference, with explicit recursion exhaustion and kernel-visible equations. -/
def inferWith (fuel : Nat) (e : RTL.Expr) : S WordIR.Ty := do
  match fuel with
  | 0 => throw "type inference recursion budget exhausted"
  | fuel+1 =>
    if let some t := (← get).typeCache[e]? then return t
    let t ← inferRawWith (inferWith fuel) e
    let _ ← bounded t.width
    modify fun c => {c with typeCache := c.typeCache.insert e t}
    return t
termination_by structural fuel

def infer (e : RTL.Expr) : S WordIR.Ty := inferWith defaultNormalizeFuel e

def inferRaw (e : RTL.Expr) : S WordIR.Ty :=
  inferRawWith (inferWith (defaultNormalizeFuel-1)) e


private def asExpr (w : Nat) (sign : Bool) (a : WordIR.Word) : WordIR.Expr w := .resize sign a.expr
private def truth (a : WordIR.Word) : WordIR.Expr 1 := .reduce .any a.expr
private def boolWord (a : WordIR.Expr 1) : WordIR.Word := ⟨1,false,a⟩

/-- Preserve the old literal and named-index paths without allocating an extra
normalized index word for a literal. -/
def indexIsAtomic : RTL.Expr → Bool
  | .lit .. | .ident .. => true
  | _ => false

/-- Static bit selection uses the actual index type, including its sign bit. -/
def indexStaticWith (x : WordIR.Word) (index : Nat) (indexWidth : Nat)
    (indexSigned : Bool) (target : Nat) : S WordIR.Word := do
  if index >= x.width || (indexSigned && index >= 2^(indexWidth-1)) then
    if (← get).options.undefZero then return ⟨target,false,.const 0⟩
    else throw "out-of-range bit selection"
  return ⟨target,false,.resize false (.extract index x.expr : WordIR.Expr 1)⟩

/-- Keep the full-domain fast path; otherwise require a proved value range.
The range check excludes signed negative values as well as unsigned overflow. -/
def indexDynamicSafe (words : Array WordIR.Word) (baseWidth : Nat)
    (index : WordIR.Word) : Bool :=
  if !index.signed && 2^index.width ≤ baseWidth then true
  else WordRange.indexSafe words baseWidth index

/-- Strict dynamic selection accepts only a safe full type domain or a proved
safe value range. Explicit zero refinement skips the analysis entirely. -/
def indexDynamicWith (x index : WordIR.Word) (target : Nat) : S WordIR.Word := do
  let context ← get
  if !(if context.options.undefZero then true else
      indexDynamicSafe context.words x.width index) then
    throw "dynamic bit select may be out of bounds; use a bounded index or explicit --undef-zero"
  let r : WordIR.Expr 1 := .extract 0 (.shift false false x.expr index.expr)
  let r := if index.signed then .mux (.extract (index.width-1) index.expr) (.const 0) r else r
  return ⟨target,false,.resize false r⟩

/-- Compute source-equation contracts once, only when a strict selector needs
more than the existing unsigned full-domain rule. The equality certificate
ties every installed bound to the canonical declaration/equation maps. -/
def prepareRanges (context : Context) : Context :=
  match context.sourceRanges with
  | some _ => context
  | none =>
    let certified := SourceRange.certify context.declarations context.equations
    {context with
      sourceRanges := some certified
      rangeCache := WordInputRange.Cache.empty
        (SourceRange.optionalBounds (some certified)) context.words}

/-- Extend the certified summary across only the unpublished analysis suffix.
The Word definitions themselves and all synthesis graph state stay fixed. -/
def refreshRanges (context : Context) : Context :=
  let prepared := prepareRanges context
  {prepared with rangeCache := prepared.rangeCache.refresh}

/-- Actual dynamic selector used by normalization. Source-derived input
contracts and an intrinsically valid Word-prefix cache justify its strict
acceptance. The unscoped v0.16 helper remains available with its old contract. -/
def indexDynamicScopedWith (x index : WordIR.Word) (target : Nat) : S WordIR.Word :=
  fun context =>
    let selected : WordIR.Expr 1 := .extract 0 (.shift false false x.expr index.expr)
    let selected := if index.signed then
      .mux (.extract (index.width-1) index.expr) (.const 0) selected else selected
    let word : WordIR.Word := ⟨target,false,.resize false selected⟩
    if context.options.undefZero || (!index.signed && 2^index.width ≤ x.width) then
      .ok (word,context)
    else
      let ready := refreshRanges context
      if ready.rangeCache.indexSafe x.width index then .ok (word,ready)
      else .error "dynamic bit select may be out of bounds; use a bounded index or explicit --undef-zero"

/-- Legacy fallback is retained for atomic indices and RTL outside the exact
source fragment. General source indices use the verified WordIR constant fold,
which can fold a chosen MUX branch despite unknown values in the other branch. -/
def normalizeIndexWith (recur : RTL.Expr → Nat → Option Bool → S WordIR.Word)
    (x : WordIR.Word) (index : RTL.Expr) (target : Nat) : S WordIR.Word := do
  let it ← infer index
  let legacy : S WordIR.Word := do
    match constNat index with
    | .ok i => indexStaticWith x i it.width it.signed target
    | .error _ => indexDynamicScopedWith x (← recur index 0 none) target
  if indexIsAtomic index then legacy
  else
    match SourceSizing.SourceExpr.ofRTL index with
    | none => legacy
    | some _ =>
      let i ← recur index 0 none
      match WordConstEval.constantValue (← get).words i.expr with
      | some value => indexStaticWith x value.toNat i.width i.signed target
      | none => indexDynamicScopedWith x i target

/-- Publish the actual normalized node and return its typed shared reference. -/
def internWord (key : RTL.Expr × Nat × Option Bool) (raw : WordIR.Word) : S WordIR.Word := do
  let id := (← get).words.size
  let r : WordIR.Word := ⟨raw.width,raw.signed,.ref raw.width id⟩
  modify fun c => {c with
    words := c.words.push raw
    rangeCache := c.rangeCache.push raw
    wordCache := c.wordCache.insert key r
    wordNodes := c.wordNodes+1}
  return r

def normalizeRawWith (recur : RTL.Expr → Nat → Option Bool → S WordIR.Word)
    (e : RTL.Expr) (cw : Nat) (cs : Option Bool) : S WordIR.Word := do
  let ty ← infer e
  let w ← bounded (max ty.width cw)
  let sign := ty.signed && cs.getD true
  match e with
  | .ident name => return ⟨w,sign,.resize sign (.input ty.width name)⟩
  | .lit v explicit =>
    let sourceW := explicit.getD ty.width
    return ⟨w,sign,.resize sign (.const (BitVec.ofNat sourceW v))⟩
  | .undef value mask explicit =>
    let n := explicit.getD w
    if mask != 2^n-1 && !(← get).options.undefZero then
      throw "X/Z literal requires explicit --undef-zero; this selects a two-state don't-care refinement"
    modify fun s => {s with undefBits := s.undefBits+n}
    return ⟨w,false,.resize false (.const (BitVec.ofNat n (Nat.land value mask)))⟩
  | .cast n inner =>
    let x ← recur inner n none
    return ⟨w,false,.resize false (.resize x.signed x.expr : WordIR.Expr n)⟩
  | .coerce count storedSign inner =>
    let n ← castWidth count
    let x ← recur inner n none
    return ⟨w,sign,.resize (storedSign && cs.getD true) (.resize x.signed x.expr : WordIR.Expr n)⟩
  | .signed requested inner =>
    let x ← recur inner 0 none
    return ⟨w,sign,.resize (requested && cs.getD true) x.expr⟩
  | .unary op a =>
    if op == "!" then return ⟨w,false,.resize false (.unary .bnot (truth (← recur a 0 none)))⟩
    if ["&","|","^","~&","~|","~^","^~"].contains op then
      let x ← recur a 0 none
      let reduction : WordIR.Reduction := if op == "&" || op == "~&" then .all
        else if op == "|" || op == "~|" then .any else .parity
      let r : WordIR.Expr 1 := .reduce reduction x.expr
      let r := if ["~&","~|","~^","^~"].contains op then .unary .bnot r else r
      return ⟨w,false,.resize false r⟩
    let x := asExpr w sign (← recur a w (some sign))
    if op == "~" then return ⟨w,sign,.unary .bnot x⟩
    if op == "-" then return ⟨w,sign,.unary .neg x⟩
    if op == "+" then return ⟨w,sign,x⟩
    throw s!"unsupported unary operator '{op}'"
  | .binary op a b =>
    if ["&&","||"].contains op then
      let x := truth (← recur a 0 none); let y := truth (← recur b 0 none)
      return ⟨w,false,.resize false (.binary (if op == "&&" then .band else .bor) x y)⟩
    if ["==","!=","<",">","<=",">="].contains op then
      let aty ← infer a; let bt ← infer b
      let n := max aty.width bt.width; let signed := aty.signed && bt.signed
      let x := asExpr n signed (← recur a n (some signed))
      let y := asExpr n signed (← recur b n (some signed))
      let r : WordIR.Expr 1 := if op == "==" || op == "!=" then .compare .eq signed x y
        else if op == ">" || op == "<=" then .compare .lt signed y x else .compare .lt signed x y
      let r := if ["!=","<=",">="].contains op then .unary .bnot r else r
      return ⟨w,false,.resize false r⟩
    let x := asExpr w sign (← recur a w (some sign))
    if ["<<",">>","<<<",">>>"].contains op then
      let y ← recur b 0 none
      return ⟨w,sign,.shift (op == "<<" || op == "<<<") (op == ">>>" && sign) x y.expr⟩
    let y := asExpr w sign (← recur b w (some sign))
    if op == "%" && (← get).options.remainderMode != "off" then
      if sign then throw "V51 constant remainder requires unsigned operands"
      let context ← get
      let some divisor := WordConstEval.constantValue context.words y
        | throw "V51 remainder divisor must be a checked constant"
      if divisor.toNat == 0 then throw "V51 source remainder rejects a zero divisor"
      let compiled ← fromExcept (if context.options.remainderMode == "wide" then
        ConstantRemainderV51.compileWideChecked context.words x divisor
        else if context.options.remainderMode == "folded" then
          ConstantRemainderV51.compileFoldedChecked context.words x divisor
        else ConstantRemainderV51.compileNarrowChecked context.words x divisor)
      set {context with
        words := compiled.words,
        rangeCache := WordInputRange.Cache.empty (SourceRange.optionalBounds context.sourceRanges) compiled.words,
        wordNodes := context.wordNodes + compiled.words.size - context.words.size}
      return ⟨w,false,compiled.expr⟩
    let code ← match op with
      | "+" => pure WordIR.BinOp.add | "-" => pure .sub | "*" => pure .mul
      | "&" => pure .band | "|" => pure .bor | "^" | "~^" | "^~" => pure .bxor
      | _ => throw s!"unsupported runtime operator '{op}'"
    let r : WordIR.Expr w := .binary code x y
    return ⟨w,sign,if op == "~^" || op == "^~" then .unary .bnot r else r⟩
  | .mux c a b =>
    let condition ← recur c 0 none
    -- A verified constant condition selects its branch before normalizing the
    -- unused branch. This preserves constant-index acceptance when that unused
    -- branch contains a dynamic select rejected by the strict bounds policy.
    match WordConstEval.constantValue (← get).words condition.expr with
    | some value =>
      if value.toNat != 0 then
        let x := asExpr w sign (← recur a w (some sign))
        return ⟨w,sign,x⟩
      else
        let y := asExpr w sign (← recur b w (some sign))
        return ⟨w,sign,y⟩
    | none =>
      let x := asExpr w sign (← recur a w (some sign))
      let y := asExpr w sign (← recur b w (some sign))
      return ⟨w,sign,.mux (truth condition) x y⟩
  | .concat xs =>
    match xs.toList with
    | [] => throw "empty concatenation"
    | first :: rest =>
      let initial ← recur first 0 none
      let result ← normalizeConcatTailWith recur rest initial
      return ⟨w,false,.resize false result.expr⟩
  | .replicate count a =>
    let n ← fromExcept (constNat count)
    if n == 0 then throw "zero repetition"
    let x ← recur a 0 none
    let result := repeatWordFrom x x (n-1)
    return ⟨w,false,.resize false result.expr⟩
  | .slice a _ lo =>
    let x ← recur a 0 none; let l ← fromExcept (constNat lo)
    return ⟨w,false,.resize false (.extract l x.expr : WordIR.Expr ty.width)⟩
  | .part a start count plus =>
    let x ← recur a 0 none; let n ← fromExcept (constNat count)
    let ix ← recur start 0 none
    let safe ← match constNat start with
      | .ok v =>
        let negative := ix.signed && v >= 2^(ix.width-1)
        pure (!negative && (if plus then v+n <= x.width else v+1 >= n && v < x.width))
      | .error _ => pure (!ix.signed && (if plus then 2^ix.width-1+n <= x.width else n == 1 && 2^ix.width <= x.width))
    if !safe && !(← get).options.undefZero then
      throw "indexed part select may be out of bounds; use a bounded index or explicit --undef-zero"
    -- Padding keeps the defined bits of a partially out-of-range selection.
    -- In particular, a[1 -: 4] has two defined upper bits; it is not all zero.
    let padded : WordIR.Expr (x.width+(n-1)) := .concat x.expr (.const (BitVec.ofNat (n-1) 0))
    let selected : WordIR.Expr n ← if plus then
      if ix.signed then
        let iw ← bounded (max (ix.width+1) (Nat.log2 (x.width+n)+2))
        let offset : WordIR.Expr iw := .binary .add (.resize true ix.expr) (.const (BitVec.ofNat iw (n-1)))
        pure (.extract 0 (.shift false false padded offset))
      else pure (.extract 0 (.shift false false x.expr ix.expr))
    else
      let r : WordIR.Expr n := .extract 0 (.shift false false padded ix.expr)
      pure (if ix.signed then .mux (.extract (ix.width-1) ix.expr) (.const 0) r else r)
    return ⟨w,false,.resize false selected⟩
  | .index a ix =>
    let x ← recur a 0 none
    normalizeIndexWith recur x ix w
  | .call _ _ =>
    let v ← fromExcept (constEval e)
    return ⟨w,sign,.const (BitVec.ofNat w v)⟩
  | .stringLit st =>
    if st.toList.any (fun c => c.toNat > 255) then
      throw "hardware string constants currently require byte-valued characters"
    let v := st.toList.foldl (fun n c => n*256+c.toNat) 0
    return ⟨w,false,.const (BitVec.ofNat w v)⟩

/-- Actual normalization and memoization, total in the source recursion budget. -/
def normalizeWith (fuel : Nat) (e : RTL.Expr) (contextWidth : Nat := 0)
    (contextSign : Option Bool := none) : S WordIR.Word := do
  match fuel with
  | 0 => throw "normalization recursion budget exhausted"
  | fuel+1 =>
    let key := (e,contextWidth,contextSign)
    if let some r := (← get).wordCache[key]? then return r
    let raw ← normalizeRawWith (fun e w sign => normalizeWith fuel e w sign) e contextWidth contextSign
    internWord key raw
termination_by structural fuel

def normalize (e : RTL.Expr) (contextWidth : Nat := 0)
    (contextSign : Option Bool := none) : S WordIR.Word :=
  normalizeWith defaultNormalizeFuel e contextWidth contextSign

def normalizeRaw (e : RTL.Expr) (cw : Nat) (cs : Option Bool) : S WordIR.Word :=
  normalizeRawWith (fun e w sign => normalizeWith (defaultNormalizeFuel-1) e w sign) e cw cs


def signedResize (a : Bus) (w : Nat) (sign : Bool) : Bus :=
  let fill := if sign && a.width > 0 then a.bits[a.width-1]! else 0
  Bus.ofArray ((Array.range w).map fun i => a.bits[i]?.getD fill)

def arithmeticShift (a b : Bus) : Build Bus := do
  let mut out := a
  for k in [0:b.width] do
    let amount := 2^k
    let fill := out.bits[a.width-1]?.getD 0
    let moved := Bus.ofArray ((Array.range a.width).map fun i => out.bits[i+amount]?.getD fill)
    out ← select b.bits[k]! moved out
  return out

/-- Primitive dispatch shared by production lowering and its composition proofs. -/
def compileUnary (op : WordIR.UnaryOp) (width : Nat) (a : Bus) : Build Bus :=
  match op with | .bnot => unary inv a | .neg => sub (literal width 0) a

def compileBinary (op : WordIR.BinOp) (a b : Bus) : Build Bus :=
  match op with
  | .add => add a b | .sub => sub a b | .mul => multiply a b
  | .band => binary and2 a b | .bor => binary or2 a b | .bxor => binary xor2 a b

def compileShift (left arithmetic : Bool) (a b : Bus) : Build Bus :=
  if !left && arithmetic then arithmeticShift a b else shift a b left

def compileCompare (op : WordIR.Compare) (signed : Bool) (a b : Bus) : Build Bus := do
  let r ← if op == .eq then equal a b else do
    let lt ← less a b
    if signed then
      let x := a.bits[a.width-1]?.getD 0; let y := b.bits[b.width-1]?.getD 0
      mux (← xor2 x y) x lt
    else pure lt
  return Bus.ofArray #[r]

def compileReduce (op : WordIR.Reduction) (a : Bus) : Build Bus := do
  let mut r := if op == .all then 1 else 0
  for x in a.bits do
    r ← match op with | .all => and2 r x | .any => or2 r x | .parity => xor2 r x
  return Bus.ofArray #[r]

/-- Bound recursive word-reference/expression depth independently of graph allocation. -/
def defaultLowerFuel : Nat := 4096

/-- The production word lowering engine is total and kernel-reducible.
Input resolution is supplied by the elaborated design resolver. The depth budget
also makes malformed cyclic word tables fail with a diagnostic. -/
def lowerWordWith (input : String → S Bus) (fuel : Nat) {width : Nat}
    (expr : WordIR.Expr width) : S Bus := do
  match fuel with
  | 0 => throw "word lowering recursion budget exhausted (possible cyclic word-IR reference)"
  | fuel+1 =>
    match expr with
    | .input w name =>
      let b ← input name
      if b.width ≠ w then throw "word-IR input width mismatch"
      return b
    | .ref w id =>
      let some node := (← get).words[id]? | throw "invalid word-IR reference"
      if node.width ≠ w then throw "word-IR width mismatch"
      if let some b := (← get).lowered[id]? then
        if b.width ≠ w then throw "word-IR cached bus width mismatch"
        return b
      let b ← lowerWordWith input fuel node.expr
      if b.width ≠ w then throw "word-IR lowered bus width mismatch"
      modify fun s => {s with lowered := s.lowered.insert id b}
      return b
    | .const v => pure (literal width v.toNat)
    | .resize sign a => return signedResize (← lowerWordWith input fuel a) width sign
    | .unary op a => do
      let a ← lowerWordWith input fuel a
      liftBuild (compileUnary op width a)
    | .binary op a b => do
      let a ← lowerWordWith input fuel a; let b ← lowerWordWith input fuel b
      liftBuild (compileBinary op a b)
    | .mux c a b => do
      let c ← lowerWordWith input fuel c; let a ← lowerWordWith input fuel a
      let b ← lowerWordWith input fuel b
      liftBuild (select c.bits[0]! a b)
    | .shift left arithmetic a amount => do
      let a ← lowerWordWith input fuel a; let b ← lowerWordWith input fuel amount
      liftBuild (compileShift left arithmetic a b)
    | .compare op signed a b => do
      let a ← lowerWordWith input fuel a; let b ← lowerWordWith input fuel b
      liftBuild (compileCompare op signed a b)
    | .reduce op a => do
      let a ← lowerWordWith input fuel a
      liftBuild (compileReduce op a)
    | .concat hi lo => do
      let hi ← lowerWordWith input fuel hi; let lo ← lowerWordWith input fuel lo
      return Bus.ofArray (lo.bits ++ hi.bits)
    | .extract lo a =>
      return resize (Bus.ofArray ((← lowerWordWith input fuel a).bits.extract lo (lo+width))) width
termination_by structural fuel

/-- The already-resolved input path is total and visible to kernel proofs.
Only a genuinely unresolved design signal invokes the frontend resolver. -/
def resolveCached (missing : String → S Bus) (name : String) : S Bus := do
  if let some b := (← get).values[name]? then return b
  missing name

/-- One real unresolved-signal step; callbacks expose its recursive dependencies. -/
def resolveMissingWith (normalizer : RTL.Expr → Nat → S WordIR.Word)
    (input : String → S Bus) (name : String) : S Bus := do
  let d ← decl name
  if (← get).visiting.contains name then throw s!"combinational cycle involving '{name}'"
  let eq ← match (← get).equations[name]? with
    | some e => pure e | none => throw s!"reachable undriven signal '{name}'"
  if eq.clock.isSome then throw s!"state '{name}' was not preallocated"
  modify fun c => {c with visiting := c.visiting.insert name}
  let x ← normalizer eq.rhs d.width
  let b := resize (← lowerWordWith input defaultLowerFuel x.expr) d.width
  modify fun c => {c with values := c.values.insert name b,visiting := c.visiting.erase name}
  return b


/-- Bound lazy combinational-name recursion separately from source and word recursion. -/
def defaultResolveFuel : Nat := 4096

def resolveWith (fuel : Nat) (name : String) : S Bus := do
  match fuel with
  | 0 => throw "signal resolution recursion budget exhausted"
  | fuel+1 =>
    resolveCached (resolveMissingWith (fun e w => normalize e w) (resolveWith fuel)) name
termination_by structural fuel

def resolveMissing (name : String) : S Bus :=
  resolveMissingWith (fun e w => normalize e w)
    (resolveWith (defaultResolveFuel-1)) name

def resolve (name : String) : S Bus := resolveCached resolveMissing name

/-- Public production entry point. Source normalization, lazy signal resolution,
and Word IR traversal each have an explicit independent recursion budget. -/
def lowerWord {width : Nat} (expr : WordIR.Expr width) : S Bus :=
  lowerWordWith resolve defaultLowerFuel expr

/-- Allocate primary-input bits in increasing bit order, preserving the
existing per-node allocation budget and accumulated bus prefix. -/
def allocateInputBits (name : String) : Nat → Nat → Array Wire → S (Array Wire)
  | 0, _, bits => pure bits
  | remaining+1, bit, bits => do
    let wire ← liftBuild (fresh (.input name bit))
    allocateInputBits name remaining (bit+1) (bits.push wire)

/-- Publish primary inputs in declaration order. Non-input declarations leave
the context unchanged; duplicate names retain the existing last-write behavior. -/
def allocateInputs : List Signal → S Unit
  | [] => pure ()
  | d :: rest => do
    if d.dir == some .input then
      let bits ← allocateInputBits d.name d.width 0 #[]
      let b := Bus.ofArray bits
      modify fun s => {s with values := s.values.insert d.name b}
      liftBuild (modify fun s => {s with circuit := {s.circuit with inputs := s.circuit.inputs.push ⟨d.name,b⟩}})
    allocateInputs rest

/-- Actual initial phase shared by the production runDesign and its proofs. -/
def initializeDesign : S Unit := do
  let ds := (← get).design
  modify fun s => {s with builder := {s.builder with circuit := {s.builder.circuit with name := ds.name}}}
  allocateInputs ds.signals.toList

/-- State allocation is a separate actual phase. Its order is the original
equation order; a combinational equation contributes no state. -/
def allocateStateBits (name : String) : Nat → Nat → Array Wire → S (Array Wire)
  | 0, _, bits => pure bits
  | remaining+1, bit, bits => do
    let wire ← liftBuild (fresh (.state name bit))
    allocateStateBits name remaining (bit+1) (bits.push wire)

def allocateStates : List Equation → S Unit
  | [] => pure ()
  | eq :: rest => do
    if eq.clock.isSome then
      let d ← decl eq.name
      let bits ← allocateStateBits d.name d.width 0 #[]
      modify fun s => {s with values := s.values.insert d.name (Bus.ofArray bits)}
    allocateStates rest

def resolveResetBit (width bit : Nat) (resetSpec : Option (String × Bool × Nat)) :
    S (Option (Wire × Bool × Bool)) := do
  match resetSpec with
  | none => return none
  | some (name,high,value) =>
    let r ← resolve name
    if r.width != 1 then throw "asynchronous reset must be one bit"
    return some (r.bits[0]!,high,(BitVec.ofNat width value).getLsbD bit)

def publishFlop (flop : DFF) : S Unit :=
  liftBuild (modify fun s => {s with circuit := {s.circuit with
    flops := s.circuit.flops.push flop}})

def publishInitialValue (entry : Wire × Bool) : S Unit :=
  liftBuild (modify fun s => {s with circuit := {s.circuit with
    initialValues := s.circuit.initialValues.push entry}})

/-- The actual per-bit DFF publication loop. Reset resolution remains inside
each iteration, exactly as in the original production loop. -/
def compileFlopBits (q d : Bus) (clock : Wire)
    (resetSpec : Option (String × Bool × Nat)) : Nat → Nat → S Unit
  | 0, _ => pure ()
  | remaining+1, bit => do
    let reset ← resolveResetBit q.width bit resetSpec
    publishFlop {q:=q.bits[bit]!,d:=d.bits[bit]!,clock,asyncReset:=reset}
    compileFlopBits q d clock resetSpec remaining (bit+1)

/-- Publish explicit initialization in the same low-to-high state-bit order. -/
def publishInitialBits (q : Bus) (value : Nat) : Nat → Nat → S Unit
  | 0, _ => pure ()
  | remaining+1, bit => do
    publishInitialValue (q.bits[bit]!, (BitVec.ofNat q.width value).getLsbD bit)
    publishInitialBits q value remaining (bit+1)

def checkClock (clock : String) (clk : Bus) (clockBefore : Option Wire) : S Wire := do
  if clk.width != 1 then throw s!"clock '{clock}' must be one bit"
  let cw := clk.bits[0]!
  if let .input _ _ := (← get).builder.circuit.nodes[cw]! then pure ()
    else throw "clock must resolve to a primary input"
  if let some old := clockBefore then
    if old != cw then throw "multiple clock domains are not supported"
  return cw

/-- Compile one clocked source equation against the preallocated current-state
bindings. No new state value is installed while other RHSs are compiled. -/
def compileClockedState (eq : Equation) (clock : String)
    (clockBefore : Option Wire) : S (Option Wire) := do
  let q ← resolve eq.name; let clk ← resolve clock
  let cw ← checkClock clock clk clockBefore
  let x ← normalize eq.rhs q.width
  let d := resize (← lowerWord x.expr) q.width
  compileFlopBits q d cw eq.asyncReset q.width 0
  if let some value := (← decl eq.name).init then
    publishInitialBits q value q.width 0
  return some cw

/-- Compile sequential equations while threading the same common-clock check
as the original production loop. Purely combinational lists leave it intact. -/
def compileStates : List Equation → Option Wire → S (Option Wire)
  | [], commonClock => pure commonClock
  | eq :: rest, clockBefore => do
    let nextClock ← match eq.clock with
      | none => pure clockBefore
      | some clock => compileClockedState eq clock clockBefore
    compileStates rest nextClock

/-- Publish the bus returned by the actual resolver without allocating gates. -/
def publishOutput (name : String) (bus : Bus) : S Unit :=
  liftBuild (modify fun s => {s with circuit := {s.circuit with
    outputs := s.circuit.outputs.push ⟨name,bus⟩}})

/-- Resolve and publish outputs in declaration order. -/
def resolveOutputs : List Signal → S Unit
  | [] => pure ()
  | d :: rest => do
    if d.dir == some .output then
      let b ← resolve d.name
      publishOutput d.name b
    resolveOutputs rest

/-- Validate every equation, including ones unreachable from outputs. Unused
declarations without an equation retain their existing permitted behavior. -/
def validateEquations : List Equation → S Unit
  | [] => pure ()
  | eq :: rest => do
    let _ ← resolve eq.name
    validateEquations rest

/-- Extract the actual final circuit only after the structural checker succeeds. -/
def finishCircuit : S Circuit := do
  let c := (← get).builder.circuit
  fromExcept (Backend.check c)
  return c

def runDesign : S Circuit := do
  let ds := (← get).design
  initializeDesign
  allocateStates ds.equations.toList
  let _ ← compileStates ds.equations.toList none
  resolveOutputs ds.signals.toList
  validateEquations ds.equations.toList
  finishCircuit

structure Result where
  circuit : Circuit
  wordNodes : Nat
  undefBits : Nat
  words : Array WordIR.Word
  equationWords : Array (String × WordIR.Word)

/-- The production declaration map: later entries with the same name win. -/
def declarationMap (d : Design) : Std.HashMap String Signal :=
  d.signals.foldl (fun m s => m.insert s.name s) {}

/-- The production equation map: later entries with the same name win. -/
def equationMap (d : Design) : Std.HashMap String Equation :=
  d.equations.foldl (fun m s => m.insert s.name s) {}

/-- Cold entry context used by the actual synthesizeDetailed call. -/
def initialContext (d : Design) (options : Options := {}) : Context :=
  {design := d, options, declarations := declarationMap d, equations := equationMap d}

def synthesizeDetailed (d : Design) (options : Options := {}) : Except String Result := do
  let action : S (Circuit × Array (String × WordIR.Word)) := do
    let c ← runDesign
    let mut roots := #[]
    for equation in d.equations do
      let signal ← decl equation.name
      roots := roots.push (equation.name,← normalize equation.rhs signal.width)
    return (c,roots)
  let ((c,roots),s) ← action (initialContext d options)
  return ⟨c,s.wordNodes,s.undefBits,s.words,roots⟩
def synthesize (d : Design) (options : Options := {}) : Except String Circuit := do
  return (← synthesizeDetailed d options).circuit
end LeanEDA.Synth
