import LeanEDA.Frontend
import LeanEDA.WordIR
import Mathlib.Data.BitVec

/-!
# Independent contextual source-expression semantics

This source fragment admits declared identifiers of mixed width and signedness,
sized and unsized literals, arithmetic and bitwise operations, comparisons,
shifts, conditional expressions, logical operations, signedness casts, internal
assignment-width boundaries, typed conversions, all seven reductions, arbitrary
finite concatenations, literal-count replication, literal-index/slice reads, and
arbitrary supported-expression dynamic bit reads. Canonical structural literals retain both unsized and
explicit-width syntax. The semantics uses standard `BitVec` arithmetic;
it does not call the normalizer, lowerer, or generated circuit evaluator.

`SourceExpr.cast` embeds the elaborator's internal `RTL.Expr.cast`. It is not a
claim about parsing SystemVerilog size-cast syntax. `SourceExpr.signed` embeds
the self-determined `$signed` / `$unsigned` boundary. `SourceExpr.coerce` and
`SourceExpr.coerceSized` embed elaborated typed conversions with unsized and
explicitly sized literal widths. Explicit literals are evaluated modulo their
own width while retaining the original AST; general constant-expression
evaluation of conversion widths remains outside this source model.

Unsized positive literals use the explicit LeanEDA policy
`max 32 (Nat.log2 value + 2)`, with signed type. Arithmetic expression width is
then determined by operand and enclosing widths. This is a precise model of
LeanEDA's current policy, not a claim to cover all simulator modes for unsized
integer expressions or the complete SystemVerilog language. The model operates
on constructed/elaborated ASTs: it does not assert that the parser accepts every
`SourceExpr.unsized` value. The native decimal parser rejects
unsized decimal literals above `2147483647`.

The structural model is total, including empty concatenations and zero repeats;
production success requires its separate width/count guards. Selection uses a
two-state zero-refinement value for negative/out-of-range offsets. This does not
assert that default synthesis accepts those reads: its conservative bounds checks
and explicit undefined-value policy remain separate. Indexed part selects, and arbitrary constant-expression counts remain outside
this source fragment.
-/
namespace LeanEDA.SourceSizing

abbrev TypeEnv := String → WordIR.Ty
abbrev ValueEnv := (width : Nat) → String → BitVec width

/-- Width conversion of an already evaluated bitvector. Sign controls only
extension; narrowing always retains the low bits. -/
def resize (target : Nat) (sign : Bool) (value : BitVec source) : BitVec target :=
  if sign then value.signExtend target else value.setWidth target

@[simp] theorem resize_false (target : Nat) (value : BitVec source) :
    resize target false value = value.setWidth target := rfl

@[simp] theorem resize_true (target : Nat) (value : BitVec source) :
    resize target true value = value.signExtend target := rfl

theorem resize_eq_ofInt (target : Nat) (sign : Bool) (value : BitVec source) :
    resize target sign value =
      BitVec.ofInt target (if sign then value.toInt else Int.ofNat value.toNat) := by
  cases sign <;> simp [resize, BitVec.signExtend]

@[simp] theorem resize_same (sign : Bool) (value : BitVec width) :
    resize width sign value = value := by
  cases sign <;> simp [resize]

theorem resize_narrow (target : Nat) (sign : Bool) (value : BitVec source)
    (h : target ≤ source) : resize target sign value = value.setWidth target := by
  cases sign
  · rfl
  · exact BitVec.signExtend_eq_setWidth_of_le value h

theorem resize_zero_extend_toNat (target : Nat) (value : BitVec source)
    (h : source ≤ target) : (resize target false value).toNat = value.toNat := by
  rw [resize_false, ← BitVec.setWidth'_eq h, BitVec.toNat_setWidth']

theorem resize_sign_extend_toInt (target : Nat) (value : BitVec source)
    (h : source ≤ target) : (resize target true value).toInt = value.toInt :=
  BitVec.toInt_signExtend_of_le h

theorem resize_low_bits (target : Nat) (sign : Bool) (value : BitVec source)
    (h : target ≤ source) :
    (resize target sign value).toNat = value.toNat % 2^target := by
  rw [resize_narrow target sign value h, BitVec.toNat_setWidth]

theorem resize_signed_high_bit (target : Nat) (value : BitVec source) (i : Nat)
    (lo : source ≤ i) (hi : i < target) :
    (resize target true value).getLsbD i = value.msb := by
  rw [resize_true, BitVec.getLsbD_signExtend]
  simp [hi, Nat.not_lt_of_ge lo]

theorem resize_unsigned_high_bit (target : Nat) (value : BitVec source) (i : Nat)
    (lo : source ≤ i) (hi : i < target) :
    (resize target false value).getLsbD i = false := by
  rw [resize_false, BitVec.getLsbD_setWidth]
  simp [hi, BitVec.getLsbD_ge value i lo]

/-- Narrowing a finite-width addition agrees with integer addition modulo the
target width, even if the original finite-width addition overflowed. -/
theorem signed_add_truncate (a b : BitVec source) (target : Nat)
    (h : target ≤ source) :
    (a + b).setWidth target = BitVec.ofInt target (a.toInt + b.toInt) := by
  rw [BitVec.setWidth_add a b h, BitVec.ofInt_add]
  change a.setWidth target + b.setWidth target =
    a.signExtend target + b.signExtend target
  rw [BitVec.signExtend_eq_setWidth_of_le a h, BitVec.signExtend_eq_setWidth_of_le b h]

/-- Signed operands of different source widths can first be extended to any
common containing width, added there, and assigned to a narrower target. -/
theorem mixed_signed_add_truncate (a : BitVec leftWidth) (b : BitVec rightWidth)
    (common target : Nat) (ha : leftWidth ≤ common) (hb : rightWidth ≤ common)
    (ht : target ≤ common) :
    (a.signExtend common + b.signExtend common).setWidth target =
      BitVec.ofInt target (a.toInt + b.toInt) := by
  rw [signed_add_truncate _ _ target ht,
    BitVec.toInt_signExtend_of_le ha, BitVec.toInt_signExtend_of_le hb]

/-- Unary operations covered by the independent source specification. -/
inductive SourceUnary where
  | pos | neg | bnot | lnot
  deriving Repr, DecidableEq

/-- All seven unary reduction spellings, including the two XNOR aliases. -/
inductive SourceReduction where
  | all | any | parity | nand | nor | xnor | xnorAlt
  deriving Repr, DecidableEq

/-- All six two-state comparisons. -/
inductive SourceCompare where
  | eq | ne | lt | le | gt | ge
  deriving Repr, DecidableEq

deriving instance DecidableEq for WordIR.BinOp

def binOpText : WordIR.BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*"
  | .band => "&" | .bor => "|" | .bxor => "^"

def unaryOpText : SourceUnary → String
  | .pos => "+" | .neg => "-" | .bnot => "~" | .lnot => "!"

def compareOpText : SourceCompare → String
  | .eq => "==" | .ne => "!=" | .lt => "<"
  | .le => "<=" | .gt => ">" | .ge => ">="

def shiftOpText (left arithmetic : Bool) : String :=
  if left then (if arithmetic then "<<<" else "<<")
  else (if arithmetic then ">>>" else ">>")

def logicalOpText (isAnd : Bool) : String := if isAnd then "&&" else "||"

def reductionOpText : SourceReduction → String
  | .all => "&" | .any => "|" | .parity => "^"
  | .nand => "~&" | .nor => "~|" | .xnor => "~^" | .xnorAlt => "^~"

/-- A Boolean result as an unsigned one-bit word. -/
def boolBit (value : Bool) : BitVec 1 := BitVec.ofNat 1 (if value then 1 else 0)

/-- Explicit literal-width policy used by the independent model. -/
def unsizedWidth (value : Nat) : Nat := max 32 (Nat.log2 value + 2)

/-- Literal syntax retained in canonical structural operands. Both unsized
literals and explicitly sized elaborator literals preserve their AST identity. -/
structure SourceConst where
  value : Nat
  explicit : Option Nat := none
  deriving Repr, DecidableEq

def SourceConst.rtl (c : SourceConst) : RTL.Expr := .lit c.value c.explicit

def SourceConst.ty (c : SourceConst) : WordIR.Ty :=
  ⟨c.explicit.getD (unsizedWidth c.value), c.explicit.isNone⟩

/-- Numeric literal meaning after truncation at the literal's own width.
Successful production evaluation additionally requires its width in 1..4096. -/
def SourceConst.eval (c : SourceConst) : Nat := c.value % 2^c.ty.width

@[simp] theorem SourceConst.sized_eval (value width : Nat) :
    (SourceConst.mk value (some width)).eval = value % 2^width := rfl

/-- An independently typed bitvector used for finite concatenation folds. -/
abbrev PackedValue := (width : Nat) × BitVec width

def concatValue (a b : PackedValue) : PackedValue := ⟨a.1 + b.1, a.2 ++ b.2⟩

def concatValuesFrom : List PackedValue → PackedValue → PackedValue
  | [], acc => acc
  | x :: xs, acc => concatValuesFrom xs (concatValue acc x)

def concatValues : List PackedValue → PackedValue
  | [] => ⟨0, 0⟩
  | x :: xs => concatValuesFrom xs x

/-- Repeated concatenation of a base bitvector to an independent accumulator. -/
def repeatValueFrom (base acc : PackedValue) : Nat → PackedValue
  | 0 => acc
  | n+1 => repeatValueFrom base (concatValue acc base) n

@[simp] theorem concatValue_width (a b : PackedValue) :
    (concatValue a b).1 = a.1 + b.1 := rfl

theorem append_toNat_add (a : BitVec m) (b : BitVec n) :
    (a ++ b).toNat = a.toNat * 2^n + b.toNat := by
  rw [BitVec.toNat_append, Nat.shiftLeft_eq]
  simpa [Nat.mul_comm] using (Nat.two_pow_add_eq_or_of_lt b.isLt a.toNat).symm

theorem concatValue_toNat (a b : PackedValue) :
    (concatValue a b).2.toNat = a.2.toNat * 2^b.1 + b.2.toNat :=
  append_toNat_add a.2 b.2

@[simp] theorem concatValuesFrom_width (xs : List PackedValue) (acc : PackedValue) :
    (concatValuesFrom xs acc).1 = acc.1 + (xs.map Sigma.fst).sum := by
  induction xs generalizing acc with
  | nil => simp [concatValuesFrom]
  | cons x xs ih => simp [concatValuesFrom, ih, Nat.add_assoc]

@[simp] theorem concatValues_width (xs : List PackedValue) :
    (concatValues xs).1 = (xs.map Sigma.fst).sum := by
  cases xs <;> simp [concatValues]

@[simp] theorem repeatValueFrom_width (base acc : PackedValue) (n : Nat) :
    (repeatValueFrom base acc n).1 = acc.1 + n*base.1 := by
  induction n generalizing acc with
  | zero => simp [repeatValueFrom]
  | succ n ih => simp [repeatValueFrom, ih, Nat.succ_mul]; omega

/-- Every unsized natural literal has a spare sign bit. -/
theorem unsized_value_nonnegative (value : Nat) :
    value < 2^(unsizedWidth value - 1) := by
  have hlog : value < 2^(Nat.log2 value + 1) := Nat.lt_log2_self
  have hwidth : Nat.log2 value + 1 ≤ unsizedWidth value - 1 := by
    unfold unsizedWidth
    omega
  exact hlog.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hwidth)

@[simp] theorem sourceConst_unsized_eval (value : Nat) :
    (SourceConst.mk value none).eval = value := by
  apply Nat.mod_eq_of_lt
  have h := unsized_value_nonnegative value
  exact h.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (Nat.sub_le _ _))

/-- The opcode is shared data, but the arithmetic is evaluated directly by
standard `BitVec` operations, independently of the Word IR evaluator. -/
def evalBinary (op : WordIR.BinOp) (a b : BitVec width) : BitVec width :=
  match op with
  | .add => a + b | .sub => a - b | .mul => a * b
  | .band => a &&& b | .bor => a ||| b | .bxor => a ^^^ b

/-- Fixed-width unary values. Logical negation's source rule below evaluates
its operand at the operand's own width before constructing a one-bit result. -/
def evalUnary (op : SourceUnary) (a : BitVec width) : BitVec width :=
  match op with
  | .pos => a | .neg => -a | .bnot => ~~~a
  | .lnot => (boolBit (a.toNat == 0)).setWidth width

/-- Comparison uses integer order only when both operands are signed. -/
def evalCompare (sign : Bool) (op : SourceCompare) (a b : BitVec width) : Bool :=
  match op with
  | .eq => a == b
  | .ne => a != b
  | .lt => if sign then decide (a.toInt < b.toInt) else decide (a.toNat < b.toNat)
  | .le => if sign then decide (a.toInt ≤ b.toInt) else decide (a.toNat ≤ b.toNat)
  | .gt => if sign then decide (a.toInt > b.toInt) else decide (a.toNat > b.toNat)
  | .ge => if sign then decide (a.toInt ≥ b.toInt) else decide (a.toNat ≥ b.toNat)

/-- Arithmetic right shift is the standard library's signed bitvector shift,
including shift amounts at least as large as the operand width. -/
def evalShift (left arithmetic : Bool) (a : BitVec width) (amount : Nat) : BitVec width :=
  if left then a <<< amount
  else if arithmetic then a.sshiftRight amount
  else a >>> amount


/-- A word is true exactly when at least one of its bits is set. This bridges
bit enumeration and numeric truth without invoking an IR or circuit evaluator. -/
theorem truth_bits (a : BitVec width) :
    ((List.range width).map a.getLsbD).any id = decide (a.toNat ≠ 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_map, Function.comp_def, id_eq, List.any_eq_true, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hbit⟩ hz
    have hzero : a = 0 := BitVec.eq_of_toNat_eq (by simpa using hz)
    simp [hzero] at hbit
  · intro hn
    by_contra h
    apply hn
    have hzero : a = 0 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have hbit : a.getLsbD i ≠ true := fun hb => h ⟨i, hi, hb⟩
      simpa using hbit
    simp [hzero]

/-- Arithmetic right shifts saturate to the sign bit at and beyond the width. -/
theorem arithmetic_shift_saturated (value : BitVec width) (amount : Nat)
    (h : width ≤ amount) :
    value.sshiftRight amount = BitVec.ofInt width (if value.toInt < 0 then -1 else 0) := by
  cases hm : value.msb with
  | false =>
    have hnonneg := BitVec.toInt_nonneg_of_msb_false hm
    rw [BitVec.sshiftRight_eq_of_msb_false hm, BitVec.ushiftRight_eq_zero h]
    simp [Int.not_lt.mpr hnonneg]
  | true =>
    have hneg := BitVec.toInt_neg_of_msb_true hm
    rw [BitVec.sshiftRight_eq_of_msb_true hm, BitVec.ushiftRight_eq_zero h]
    simp only [hneg, if_true]
    change ~~~(0 : BitVec width) = BitVec.ofInt width (Int.negSucc 0)
    rw [BitVec.ofInt_negSucc_eq_not_ofNat]
    rfl

/-- The integer quotient characterization of standard signed right shift. -/
theorem arithmetic_shift_eq_div (value : BitVec width) (amount : Nat) :
    value.sshiftRight amount =
      if width ≤ amount then BitVec.ofInt width (if value.toInt < 0 then -1 else 0)
      else BitVec.ofInt width (value.toInt / (2 : Int)^amount) := by
  split
  · exact arithmetic_shift_saturated value amount (by assumption)
  · rw [BitVec.sshiftRight_eq, Int.shiftRight_eq_div_pow]
    simp

@[simp] theorem boolBit_toNat (value : Bool) :
    (boolBit value).toNat = if value then 1 else 0 := by
  cases value <;> rfl

@[simp] theorem boolBit_nonzero (value : Bool) :
    ((boolBit value).toNat != 0) = value := by
  cases value <;> rfl

@[simp] theorem boolBit_not (value : Bool) :
    ~~~(boolBit value) = boolBit (!value) := by
  cases value <;> decide

@[simp] theorem boolBit_and (a b : Bool) :
    boolBit a &&& boolBit b = boolBit (a && b) := by
  cases a <;> cases b <;> decide

@[simp] theorem boolBit_or (a b : Bool) :
    boolBit a ||| boolBit b = boolBit (a || b) := by
  cases a <;> cases b <;> decide

/-- All seven source reductions, computed from the operand's own bits. -/
def evalReduction (op : SourceReduction) (a : BitVec width) : Bool :=
  let bits := (List.range width).map a.getLsbD
  match op with
  | .all => bits.all id | .any => bits.any id
  | .parity => bits.foldl Bool.xor false
  | .nand => !(bits.all id) | .nor => !(bits.any id)
  | .xnor | .xnorAlt => !(bits.foldl Bool.xor false)

inductive SourceExpr where
  | ident (name : String)
  | literal (width value : Nat)
  | unsized (value : Nat)
  | binary (op : WordIR.BinOp) (left right : SourceExpr)
  | xnor (alternate : Bool) (left right : SourceExpr)
  | unary (op : SourceUnary) (inner : SourceExpr)
  | compare (op : SourceCompare) (left right : SourceExpr)
  | shift (left arithmetic : Bool) (value amount : SourceExpr)
  | mux (condition yes no : SourceExpr)
  | logical (isAnd : Bool) (left right : SourceExpr)
  | signed (requested : Bool) (inner : SourceExpr)
  | cast (width : Nat) (inner : SourceExpr)
  | coerce (width : Nat) (storedSign : Bool) (inner : SourceExpr)
  | coerceSized (value literalWidth : Nat) (storedSign : Bool) (inner : SourceExpr)
  | reduce (op : SourceReduction) (inner : SourceExpr)
  | concat (xs : List SourceExpr)
  | replicate (count : SourceConst) (inner : SourceExpr)
  | indexExpr (inner index : SourceExpr)
  | slice (inner : SourceExpr) (hi lo : SourceConst)
  deriving Repr

def SourceConst.toExpr (c : SourceConst) : SourceExpr :=
  match c.explicit with
  | none => .unsized c.value
  | some width => .literal width c.value

/-- Literal bit-selection compatibility API; the canonical node retains the
whole index expression, including explicit literal width syntax. -/
abbrev SourceExpr.index (inner : SourceExpr) (ix : SourceConst) : SourceExpr :=
  .indexExpr inner ix.toExpr

/-- Identifier bit-selection compatibility API. -/
abbrev SourceExpr.indexVar (inner : SourceExpr) (name : String) : SourceExpr :=
  .indexExpr inner (.ident name)

/-- Compatibility spelling for the v0.7 addition fragment. -/
abbrev SourceExpr.add : SourceExpr → SourceExpr → SourceExpr := .binary .add

mutual
def SourceExpr.rtl (expr : SourceExpr) : RTL.Expr :=
  match expr with
  | .ident name => .ident name
  | .literal width value => .lit value (some width)
  | .unsized value => .lit value none
  | .binary op left right => .binary (binOpText op) left.rtl right.rtl
  | .xnor alternate left right => .binary (if alternate then "^~" else "~^") left.rtl right.rtl
  | .unary op inner => .unary (unaryOpText op) inner.rtl
  | .compare op left right => .binary (compareOpText op) left.rtl right.rtl
  | .shift left arithmetic value amount =>
    .binary (shiftOpText left arithmetic) value.rtl amount.rtl
  | .mux condition yes no => .mux condition.rtl yes.rtl no.rtl
  | .logical isAnd left right => .binary (logicalOpText isAnd) left.rtl right.rtl
  | .signed requested inner => .signed requested inner.rtl
  | .cast width inner => .cast width inner.rtl
  | .coerce width storedSign inner => .coerce (.lit width none) storedSign inner.rtl
  | .coerceSized value literalWidth storedSign inner =>
    .coerce (.lit value (some literalWidth)) storedSign inner.rtl
  | .reduce op inner => .unary (reductionOpText op) inner.rtl
  | .concat xs => .concat (SourceExpr.rtlList xs).toArray
  | .replicate count inner => .replicate count.rtl inner.rtl
  | .indexExpr inner ix => .index inner.rtl ix.rtl
  | .slice inner hi lo => .slice inner.rtl hi.rtl lo.rtl

termination_by structural expr

def SourceExpr.rtlList (xs : List SourceExpr) : List RTL.Expr :=
  match xs with
  | [] => []
  | x :: xs => x.rtl :: SourceExpr.rtlList xs
termination_by structural xs
end

@[simp] theorem SourceExpr.rtlList_eq_map (xs : List SourceExpr) :
    rtlList xs = xs.map rtl := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [rtlList, ih]

@[simp] theorem SourceConst.toExpr_rtl (c : SourceConst) : c.toExpr.rtl = c.rtl := by
  cases c with
  | mk value explicit => cases explicit <;> rfl

mutual
/-- Self-determined type, before an enclosing expression supplies context. -/
def SourceExpr.ty (types : TypeEnv) (expr : SourceExpr) : WordIR.Ty :=
  match expr with
  | .ident name => types name
  | .literal width _ => ⟨width, false⟩
  | .unsized value => ⟨unsizedWidth value, true⟩
  | .binary _ left right | .xnor _ left right =>
    ⟨max (left.ty types).width (right.ty types).width,
      (left.ty types).signed && (right.ty types).signed⟩
  | .unary .lnot _ => ⟨1, false⟩
  | .unary _ inner => inner.ty types
  | .compare _ _ _ | .logical _ _ _ => ⟨1, false⟩
  | .shift _ _ value _ => value.ty types
  | .mux _ yes no =>
    ⟨max (yes.ty types).width (no.ty types).width,
      (yes.ty types).signed && (no.ty types).signed⟩
  | .signed requested inner => {inner.ty types with signed := requested}
  | .cast width _ => ⟨width, false⟩
  | .coerce width storedSign _ => ⟨width, storedSign⟩
  | .coerceSized value literalWidth storedSign _ =>
    ⟨(SourceConst.mk value (some literalWidth)).eval, storedSign⟩
  | .reduce _ _ | .indexExpr _ _ => ⟨1, false⟩
  | .concat xs => ⟨SourceExpr.listWidth types xs, false⟩
  | .replicate count inner => ⟨count.eval * (inner.ty types).width, false⟩
  | .slice _ hi lo => ⟨hi.eval - lo.eval + 1, false⟩

termination_by structural expr

def SourceExpr.listWidth (types : TypeEnv) (xs : List SourceExpr) : Nat :=
  match xs with
  | [] => 0
  | x :: xs => (x.ty types).width + SourceExpr.listWidth types xs
termination_by structural xs
end

@[simp] theorem SourceExpr.listWidth_eq_sum (types : TypeEnv) (xs : List SourceExpr) :
    listWidth types xs = (xs.map (fun x => (x.ty types).width)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [listWidth, ih]

@[simp] theorem SourceConst.toExpr_ty (c : SourceConst) (types : TypeEnv) :
    c.toExpr.ty types = c.ty := by
  cases c with
  | mk value explicit => cases explicit <;> rfl

def SourceExpr.width (types : TypeEnv) (expr : SourceExpr) (contextWidth : Nat) : Nat :=
  max (expr.ty types).width contextWidth

def SourceExpr.sign (types : TypeEnv) (expr : SourceExpr) (contextSign : Option Bool) : Bool :=
  (expr.ty types).signed && contextSign.getD true

mutual
/-- Contextual bitvector evaluation. Arithmetic, bitwise operations, unary
arithmetic, shifts, and conditional branches receive their enclosing width.
Comparison operands use their own common width; shift amounts, logical
operands, and MUX conditions are self-determined. Signedness casts evaluate
at the operand's own width. Assignment and typed-conversion boundaries
truncate before their stored value is used by an outer expression. -/
def SourceExpr.eval (types : TypeEnv) (env : ValueEnv)
    (expr : SourceExpr) (contextWidth : Nat) (contextSign : Option Bool) :
      BitVec (expr.width types contextWidth) :=
  match expr, contextWidth, contextSign with
  | .ident name, cw, cs =>
    resize ((.ident name : SourceExpr).width types cw)
      ((.ident name : SourceExpr).sign types cs) (env (types name).width name)
  | .literal width value, cw, cs =>
    resize ((.literal width value : SourceExpr).width types cw)
      ((.literal width value : SourceExpr).sign types cs) (BitVec.ofNat width value)
  | .unsized value, cw, cs =>
    resize ((.unsized value : SourceExpr).width types cw)
      ((.unsized value : SourceExpr).sign types cs) (BitVec.ofNat (unsizedWidth value) value)
  | .binary op left right, cw, cs =>
    let w := (.binary op left right : SourceExpr).width types cw
    let sign := (.binary op left right : SourceExpr).sign types cs
    evalBinary op (resize w sign (left.eval types env w (some sign)))
      (resize w sign (right.eval types env w (some sign)))
  | .xnor alternate left right, cw, cs =>
    let w := (.xnor alternate left right : SourceExpr).width types cw
    let sign := (.xnor alternate left right : SourceExpr).sign types cs
    ~~~(resize w sign (left.eval types env w (some sign)) ^^^
      resize w sign (right.eval types env w (some sign)))
  | .unary .lnot inner, cw, _ =>
    resize ((.unary .lnot inner : SourceExpr).width types cw) false
      (boolBit ((inner.eval types env 0 none).toNat == 0))
  | .unary op inner, cw, cs =>
    let w := (.unary op inner : SourceExpr).width types cw
    let sign := (.unary op inner : SourceExpr).sign types cs
    evalUnary op (resize w sign (inner.eval types env w (some sign)))
  | .compare op left right, cw, _ =>
    let n := max (left.ty types).width (right.ty types).width
    let sign := (left.ty types).signed && (right.ty types).signed
    resize ((.compare op left right : SourceExpr).width types cw) false
      (boolBit (evalCompare sign op (resize n sign (left.eval types env n (some sign)))
        (resize n sign (right.eval types env n (some sign)))))
  | .shift left arithmetic value amount, cw, cs =>
    let w := (.shift left arithmetic value amount : SourceExpr).width types cw
    let sign := (.shift left arithmetic value amount : SourceExpr).sign types cs
    evalShift left (arithmetic && sign)
      (resize w sign (value.eval types env w (some sign)))
      (amount.eval types env 0 none).toNat
  | .mux condition yes no, cw, cs =>
    let w := (.mux condition yes no : SourceExpr).width types cw
    let sign := (.mux condition yes no : SourceExpr).sign types cs
    if (condition.eval types env 0 none).toNat != 0 then
      resize w sign (yes.eval types env w (some sign))
    else resize w sign (no.eval types env w (some sign))
  | .logical isAnd left right, cw, _ =>
    let a := (left.eval types env 0 none).toNat != 0
    let b := (right.eval types env 0 none).toNat != 0
    resize ((.logical isAnd left right : SourceExpr).width types cw) false
      (boolBit (if isAnd then a && b else a || b))
  | .signed requested inner, cw, cs =>
    resize ((.signed requested inner : SourceExpr).width types cw)
      (requested && cs.getD true) (inner.eval types env 0 none)
  | .cast width inner, cw, _ =>
    resize ((.cast width inner : SourceExpr).width types cw) false
      (resize width (inner.sign types none) (inner.eval types env width none))
  | .coerce width storedSign inner, cw, cs =>
    resize ((.coerce width storedSign inner : SourceExpr).width types cw)
      (storedSign && cs.getD true)
      (resize width (inner.sign types none) (inner.eval types env width none))
  | .coerceSized value literalWidth storedSign inner, cw, cs =>
    let width := (SourceConst.mk value (some literalWidth)).eval
    resize ((.coerceSized value literalWidth storedSign inner : SourceExpr).width types cw)
      (storedSign && cs.getD true)
      (resize width (inner.sign types none) (inner.eval types env width none))

  | .reduce op inner, cw, _ =>
    resize ((.reduce op inner : SourceExpr).width types cw) false
      (boolBit (evalReduction op (inner.eval types env 0 none)))
  | .concat xs, cw, _ =>
    let values := SourceExpr.evalList types env xs
    (concatValues values).2.setWidth ((.concat xs : SourceExpr).width types cw)
  | .replicate count inner, cw, _ =>
    let x : PackedValue := ⟨inner.width types 0, inner.eval types env 0 none⟩
    let repeated := if count.eval == 0 then (⟨0, 0⟩ : PackedValue)
      else repeatValueFrom x x (count.eval - 1)
    repeated.2.setWidth ((.replicate count inner : SourceExpr).width types cw)
  | .indexExpr inner ix, cw, _ =>
    let index := ix.eval types env 0 none
    let negative := (ix.ty types).signed && index.toNat >= 2^((ix.ty types).width-1)
    let selected := if negative then (0 : BitVec 1)
      else (inner.eval types env 0 none).extractLsb' index.toNat 1
    selected.setWidth ((.indexExpr inner ix : SourceExpr).width types cw)
  | .slice inner hi lo, cw, _ =>
    ((inner.eval types env 0 none).extractLsb' lo.eval (hi.eval-lo.eval+1)).setWidth
      ((.slice inner hi lo : SourceExpr).width types cw)

termination_by structural expr

def SourceExpr.evalList (types : TypeEnv) (env : ValueEnv) (xs : List SourceExpr) : List PackedValue :=
  match xs with
  | [] => []
  | x :: xs => ⟨x.width types 0, x.eval types env 0 none⟩ :: SourceExpr.evalList types env xs
termination_by structural xs
end

@[simp] theorem SourceExpr.evalList_eq_map (types : TypeEnv) (env : ValueEnv) (xs : List SourceExpr) :
    evalList types env xs = xs.map (fun x => (⟨x.width types 0, x.eval types env 0 none⟩ : PackedValue)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [evalList, ih]

/-- The value assigned to a target-width signal: evaluate the RHS with that
width as context, then retain exactly the target's low bits. The target's own
signed declaration does not change the RHS's effective signedness. -/
def SourceExpr.assign (types : TypeEnv) (env : ValueEnv) (expr : SourceExpr)
    (target : Nat) : BitVec target :=
  (expr.eval types env target none).setWidth target

theorem SourceExpr.eval_cast_eq_assign (types : TypeEnv) (env : ValueEnv)
    (expr : SourceExpr) (target cw : Nat) (cs : Option Bool) :
    (.cast target expr : SourceExpr).eval types env cw cs =
      resize (max target cw) false (expr.assign types env target) := by
  simp only [SourceExpr.eval, SourceExpr.width, SourceExpr.ty]
  rw [resize_narrow target (expr.sign types none) (expr.eval types env target none)
    (Nat.le_max_right _ _)]
  rfl

theorem SourceExpr.assign_toNat (types : TypeEnv) (env : ValueEnv)
    (expr : SourceExpr) (target : Nat) :
    (expr.assign types env target).toNat =
      (expr.eval types env target none).toNat % 2^target := by
  simp [SourceExpr.assign]

theorem SourceExpr.eval_coerce_eq_assign (types : TypeEnv) (env : ValueEnv)
    (expr : SourceExpr) (target cw : Nat) (storedSign : Bool) (cs : Option Bool) :
    (.coerce target storedSign expr : SourceExpr).eval types env cw cs =
      resize (max target cw) (storedSign && cs.getD true) (expr.assign types env target) := by
  simp only [SourceExpr.eval, SourceExpr.width, SourceExpr.ty]
  rw [resize_narrow target (expr.sign types none) (expr.eval types env target none)
    (Nat.le_max_right _ _)]
  rfl

/-- Sized conversion-width syntax has exactly the value of a conversion at
the evaluated literal width. This equality concerns semantics; `rtl` retains
the explicit size and the original, potentially overflowing, literal value. -/
theorem SourceExpr.eval_coerceSized_eq_coerce (types : TypeEnv) (env : ValueEnv)
    (expr : SourceExpr) (value literalWidth cw : Nat) (storedSign : Bool)
    (cs : Option Bool) :
    (.coerceSized value literalWidth storedSign expr : SourceExpr).eval types env cw cs =
      (.coerce (SourceConst.mk value (some literalWidth)).eval storedSign expr :
        SourceExpr).eval types env cw cs := rfl

/-- The function argument/return boundary first stores precisely the low bits
at the evaluated conversion width, then extends using the stored signedness
and the enclosing signedness context. -/
theorem SourceExpr.eval_coerceSized_eq_assign (types : TypeEnv) (env : ValueEnv)
    (expr : SourceExpr) (value literalWidth cw : Nat) (storedSign : Bool)
    (cs : Option Bool) :
    (.coerceSized value literalWidth storedSign expr : SourceExpr).eval types env cw cs =
      resize (max (SourceConst.mk value (some literalWidth)).eval cw)
        (storedSign && cs.getD true)
        (expr.assign types env (SourceConst.mk value (some literalWidth)).eval) :=
  eval_coerce_eq_assign types env expr _ cw storedSign cs

/-- With no outer width, coercion keeps the low bits independently of its
stored sign. This includes zero-width constructed ASTs in the total source
semantics; the production profile separately rejects zero effective widths. -/
theorem SourceExpr.eval_coerceSized_stored_toNat (types : TypeEnv) (env : ValueEnv)
    (expr : SourceExpr) (value literalWidth : Nat) (storedSign : Bool)
    (cs : Option Bool) :
    ((.coerceSized value literalWidth storedSign expr : SourceExpr).eval
      types env 0 cs).toNat =
      (expr.eval types env (SourceConst.mk value (some literalWidth)).eval none).toNat %
        2^(SourceConst.mk value (some literalWidth)).eval := by
  rw [eval_coerceSized_eq_assign]
  let w := (SourceConst.mk value (some literalWidth)).eval
  let stored := expr.assign types env w
  calc
    _ = stored.toNat % 2^(max w 0) :=
      (congrArg BitVec.toNat
        (resize_narrow (max w 0) (storedSign && cs.getD true) stored (by omega))).trans
          (BitVec.toNat_setWidth _ _)
    _ = stored.toNat := by rw [Nat.max_zero, Nat.mod_eq_of_lt stored.isLt]
    _ = _ := assign_toNat types env expr w

/-- An unsigned result, including a signed stored value suppressed by an
unsigned enclosing context, extends with zero bits. -/
theorem SourceExpr.eval_coerceSized_unsigned_toNat (types : TypeEnv) (env : ValueEnv)
    (expr : SourceExpr) (value literalWidth cw : Nat) (storedSign : Bool)
    (cs : Option Bool) (unsigned : (storedSign && cs.getD true) = false) :
    ((.coerceSized value literalWidth storedSign expr : SourceExpr).eval
      types env cw cs).toNat =
      (expr.assign types env (SourceConst.mk value (some literalWidth)).eval).toNat := by
  rw [eval_coerceSized_eq_assign, unsigned]
  exact resize_zero_extend_toNat _ _ (Nat.le_max_left _ _)

/-- Signed extension preserves the integer represented by the stored value,
after any narrowing at the argument or return boundary. -/
theorem SourceExpr.eval_coerceSized_signed_toInt (types : TypeEnv) (env : ValueEnv)
    (expr : SourceExpr) (value literalWidth cw : Nat) (storedSign : Bool)
    (cs : Option Bool) (signed : (storedSign && cs.getD true) = true) :
    ((.coerceSized value literalWidth storedSign expr : SourceExpr).eval
      types env cw cs).toInt =
      (expr.assign types env (SourceConst.mk value (some literalWidth)).eval).toInt := by
  rw [eval_coerceSized_eq_assign, signed]
  exact resize_sign_extend_toInt _ _ (Nat.le_max_left _ _)

theorem SourceExpr.eval_coerceSized_signed_high_bit (types : TypeEnv) (env : ValueEnv)
    (expr : SourceExpr) (value literalWidth cw i : Nat) (storedSign : Bool)
    (cs : Option Bool) (signed : (storedSign && cs.getD true) = true)
    (lo : (SourceConst.mk value (some literalWidth)).eval ≤ i)
    (hi : i < max (SourceConst.mk value (some literalWidth)).eval cw) :
    ((.coerceSized value literalWidth storedSign expr : SourceExpr).eval
      types env cw cs).getLsbD i =
      (expr.assign types env (SourceConst.mk value (some literalWidth)).eval).msb := by
  rw [eval_coerceSized_eq_assign, signed]
  exact resize_signed_high_bit _ _ i lo hi

theorem SourceExpr.eval_coerceSized_unsigned_high_bit (types : TypeEnv) (env : ValueEnv)
    (expr : SourceExpr) (value literalWidth cw i : Nat) (storedSign : Bool)
    (cs : Option Bool) (unsigned : (storedSign && cs.getD true) = false)
    (lo : (SourceConst.mk value (some literalWidth)).eval ≤ i)
    (hi : i < max (SourceConst.mk value (some literalWidth)).eval cw) :
    ((.coerceSized value literalWidth storedSign expr : SourceExpr).eval
      types env cw cs).getLsbD i = false := by
  rw [eval_coerceSized_eq_assign, unsigned]
  exact resize_unsigned_high_bit _ _ i lo hi

private def decodeUnary (op : String) (inner : SourceExpr) : Option SourceExpr :=
  match op with
  | "+" => some (.unary .pos inner) | "-" => some (.unary .neg inner)
  | "~" => some (.unary .bnot inner) | "!" => some (.unary .lnot inner)
  | "&" => some (.reduce .all inner) | "|" => some (.reduce .any inner)
  | "^" => some (.reduce .parity inner) | "~&" => some (.reduce .nand inner)
  | "~|" => some (.reduce .nor inner) | "~^" => some (.reduce .xnor inner)
  | "^~" => some (.reduce .xnorAlt inner)
  | _ => none

private def decodeBinary (op : String) (a b : SourceExpr) : Option SourceExpr :=
  match op with
  | "+" => some (.binary .add a b) | "-" => some (.binary .sub a b)
  | "*" => some (.binary .mul a b) | "&" => some (.binary .band a b)
  | "|" => some (.binary .bor a b) | "^" => some (.binary .bxor a b)
  | "~^" => some (.xnor false a b) | "^~" => some (.xnor true a b)
  | "==" => some (.compare .eq a b) | "!=" => some (.compare .ne a b)
  | "<" => some (.compare .lt a b) | "<=" => some (.compare .le a b)
  | ">" => some (.compare .gt a b) | ">=" => some (.compare .ge a b)
  | "<<" => some (.shift true false a b) | "<<<" => some (.shift true true a b)
  | ">>" => some (.shift false false a b) | ">>>" => some (.shift false true a b)
  | "&&" => some (.logical true a b) | "||" => some (.logical false a b)
  | _ => none

/-- A structural recognizer for exactly the source-model syntax. Its checked
round trip proves that each model expression embeds into a distinct RTL AST. -/
def SourceExpr.ofRTL (expr : RTL.Expr) : Option SourceExpr :=
  match expr with
  | .ident name => some (.ident name)
  | .lit value (some width) => some (.literal width value)
  | .lit value none => some (.unsized value)
  | .unary op inner => do decodeUnary op (← ofRTL inner)
  | .binary op a b => do decodeBinary op (← ofRTL a) (← ofRTL b)
  | .mux condition yes no => do return .mux (← ofRTL condition) (← ofRTL yes) (← ofRTL no)
  | .signed sign inner => do return .signed sign (← ofRTL inner)
  | .cast width inner => do return .cast width (← ofRTL inner)
  | .coerce (.lit width none) sign inner => do return .coerce width sign (← ofRTL inner)
  | .coerce (.lit value (some literalWidth)) sign inner =>
    do return .coerceSized value literalWidth sign (← ofRTL inner)
  | .concat xs => do return .concat (← xs.toList.mapM ofRTL)
  | .replicate (.lit count explicit) inner => do return .replicate ⟨count, explicit⟩ (← ofRTL inner)
  | .index inner ix => do return .indexExpr (← ofRTL inner) (← ofRTL ix)
  | .slice inner (.lit hi he) (.lit lo le) => do return .slice (← ofRTL inner) ⟨hi, he⟩ ⟨lo, le⟩
  | _ => none

termination_by sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals first | omega |
    (cases xs; simp_all; have h := List.sizeOf_lt_of_mem ‹_ ∈ _›; omega)

@[simp] theorem SourceExpr.ofRTL_rtl (expr : SourceExpr) : ofRTL expr.rtl = some expr := by
  cases expr with
  | ident name => simp [rtl, ofRTL]
  | literal width value => simp [rtl, ofRTL]
  | unsized value => simp [rtl, ofRTL]
  | binary op a b => cases op <;> simp [rtl, ofRTL, binOpText, ofRTL_rtl a, ofRTL_rtl b, decodeBinary]
  | xnor alternate a b => cases alternate <;> simp [rtl, ofRTL, ofRTL_rtl a, ofRTL_rtl b, decodeBinary]
  | unary op inner => cases op <;> simp [rtl, ofRTL, unaryOpText, ofRTL_rtl inner, decodeUnary]
  | compare op a b => cases op <;> simp [rtl, ofRTL, compareOpText, ofRTL_rtl a, ofRTL_rtl b, decodeBinary]
  | shift left arithmetic a b =>
    cases left <;> cases arithmetic <;> simp [rtl, ofRTL, shiftOpText, ofRTL_rtl a, ofRTL_rtl b, decodeBinary]
  | mux condition yes no => simp [rtl, ofRTL, ofRTL_rtl condition, ofRTL_rtl yes, ofRTL_rtl no]
  | logical isAnd a b => cases isAnd <;> simp [rtl, ofRTL, logicalOpText, ofRTL_rtl a, ofRTL_rtl b, decodeBinary]
  | signed requested inner => simp [rtl, ofRTL, ofRTL_rtl inner]
  | cast width inner => simp [rtl, ofRTL, ofRTL_rtl inner]
  | coerce width storedSign inner => simp [rtl, ofRTL, ofRTL_rtl inner]
  | coerceSized value literalWidth storedSign inner => simp [rtl, ofRTL, ofRTL_rtl inner]
  | reduce op inner => cases op <;> simp [rtl, ofRTL, reductionOpText, decodeUnary, ofRTL_rtl inner]
  | concat xs =>
    have hi : ∀ x ∈ xs, ofRTL x.rtl = some x := by
      intro x hx
      exact ofRTL_rtl x
    simp only [rtl, rtlList_eq_map, ofRTL, Array.toArray_toList]
    have roundtrip : ((xs.map rtl).mapM ofRTL : Option (List SourceExpr)) = some xs := by
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        simp only [List.map_cons, List.mapM_cons, hi x (by simp)]
        have tail : ((xs.map rtl).mapM ofRTL : Option (List SourceExpr)) = some xs :=
          ih (by intro a ha; exact hi a (by simp [ha]))
        simp [tail]
    simp [roundtrip]
  | replicate count inner => cases count; simp [rtl, ofRTL, SourceConst.rtl, ofRTL_rtl inner]
  | indexExpr inner ix => simp [rtl, ofRTL, ofRTL_rtl inner, ofRTL_rtl ix]
  | slice inner high low => cases high; cases low; simp [rtl, ofRTL, SourceConst.rtl, ofRTL_rtl inner]
termination_by sizeOf expr

theorem SourceExpr.rtl_injective : Function.Injective SourceExpr.rtl := by
  intro a b h
  have h' := congrArg ofRTL h
  simpa only [ofRTL_rtl, Option.some.injEq] using h'

/-- Executable source equality reuses the actual RTL AST's total equality and
its proved injective source embedding; nested lists need no opaque oracle. -/
instance : DecidableEq SourceExpr := fun a b =>
  if h : a.rtl = b.rtl then isTrue (SourceExpr.rtl_injective h)
  else isFalse (fun eq => h (congrArg SourceExpr.rtl eq))

@[simp] theorem SourceExpr.width_zero (types : TypeEnv) (expr : SourceExpr) :
    expr.width types 0 = (expr.ty types).width := by simp [SourceExpr.width]

@[simp] theorem SourceExpr.sign_none (types : TypeEnv) (expr : SourceExpr) :
    expr.sign types none = (expr.ty types).signed := by simp [SourceExpr.sign]

@[simp] theorem SourceConst.toExpr_width (c : SourceConst) (types : TypeEnv) :
    c.toExpr.width types 0 = c.ty.width := by simp

@[simp] theorem SourceConst.toExpr_sign (c : SourceConst) (types : TypeEnv) :
    c.toExpr.sign types none = c.ty.signed := by simp

@[simp] theorem SourceConst.toExpr_eval_toNat (c : SourceConst) (types : TypeEnv) (env : ValueEnv) :
    (c.toExpr.eval types env 0 none).toNat = c.eval := by
  cases c with
  | mk value explicit =>
    cases explicit <;>
      simp [SourceConst.toExpr, SourceConst.eval, SourceConst.ty, SourceExpr.eval,
        SourceExpr.width, SourceExpr.sign, SourceExpr.ty, Nat.max_zero]
    rw [Nat.max_zero, BitVec.signExtend_eq]
    rfl

/-- General bit selection evaluates its base and index independently of the
outer width/sign context. The result is an unsigned one-bit value. -/
theorem SourceExpr.eval_indexExpr_eq (types : TypeEnv) (env : ValueEnv)
    (inner index : SourceExpr) (cw : Nat) (cs : Option Bool) :
    (.indexExpr inner index : SourceExpr).eval types env cw cs =
      (if (index.ty types).signed &&
          (index.eval types env 0 none).toNat >= 2^((index.ty types).width-1)
       then (0 : BitVec 1)
       else (inner.eval types env 0 none).extractLsb' (index.eval types env 0 none).toNat 1).setWidth
          (max 1 cw) := rfl

@[simp] theorem SourceExpr.eval_index (types : TypeEnv) (env : ValueEnv)
    (inner : SourceExpr) (index : SourceConst) (cw : Nat) (cs : Option Bool) :
    (.index inner index : SourceExpr).eval types env cw cs =
      (if index.ty.signed && index.eval >= 2^(index.ty.width-1)
       then (0 : BitVec 1)
       else (inner.eval types env 0 none).extractLsb' index.eval 1).setWidth (max 1 cw) := by
  simp only [SourceExpr.index,eval_indexExpr_eq,SourceConst.toExpr_ty,SourceConst.toExpr_eval_toNat]

@[simp] theorem SourceExpr.eval_indexVar (types : TypeEnv) (env : ValueEnv)
    (inner : SourceExpr) (name : String) (cw : Nat) (cs : Option Bool) :
    (.indexVar inner name : SourceExpr).eval types env cw cs =
      (if (types name).signed && (env (types name).width name).toNat >= 2^((types name).width-1)
       then (0 : BitVec 1)
       else (inner.eval types env 0 none).extractLsb' (env (types name).width name).toNat 1).setWidth
          (max 1 cw) := by
  simp [SourceExpr.indexVar,eval_indexExpr_eq,SourceExpr.eval,SourceExpr.ty,
    SourceExpr.width,SourceExpr.sign,Nat.max_zero]
  rw [Nat.max_zero,resize_same]

theorem SourceExpr.indexExpr_context_sign_independent (types : TypeEnv) (env : ValueEnv)
    (inner index : SourceExpr) (cw : Nat) (cs : Option Bool) :
    (.indexExpr inner index : SourceExpr).eval types env cw cs =
      (.indexExpr inner index : SourceExpr).eval types env cw none := rfl

/-- The bitvector extractor has total zero behavior beyond its source width. -/
theorem extract_bit_out_of_range (value : BitVec width) (offset : Nat) (h : width ≤ offset) :
    value.extractLsb' offset 1 = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_zero]
  have hh : value.getLsbD (offset+i) = false := BitVec.getLsbD_ge value _ (by omega)
  simp [hh]

theorem SourceExpr.indexExpr_negative_zero (types : TypeEnv) (env : ValueEnv)
    (inner index : SourceExpr) (cw : Nat) (cs : Option Bool)
    (signed : (index.ty types).signed = true)
    (negative : 2^((index.ty types).width-1) ≤ (index.eval types env 0 none).toNat) :
    (.indexExpr inner index : SourceExpr).eval types env cw cs = 0 := by
  simp [eval_indexExpr_eq,signed,negative,SourceExpr.width,SourceExpr.ty]

theorem SourceExpr.indexExpr_out_of_range_zero (types : TypeEnv) (env : ValueEnv)
    (inner index : SourceExpr) (cw : Nat) (cs : Option Bool)
    (outside : inner.width types 0 ≤ (index.eval types env 0 none).toNat) :
    (.indexExpr inner index : SourceExpr).eval types env cw cs = 0 := by
  rw [eval_indexExpr_eq]
  have hz := extract_bit_out_of_range (inner.eval types env 0 none)
    (index.eval types env 0 none).toNat outside
  split <;> simp_all [SourceExpr.width,SourceExpr.ty]

theorem SourceExpr.binary_left_context_width (types : TypeEnv) (op : WordIR.BinOp)
    (a b : SourceExpr) (cw : Nat) :
    a.width types ((.binary op a b : SourceExpr).width types cw) =
      (.binary op a b : SourceExpr).width types cw := by
  simp only [SourceExpr.width, SourceExpr.ty]
  omega

theorem SourceExpr.binary_right_context_width (types : TypeEnv) (op : WordIR.BinOp)
    (a b : SourceExpr) (cw : Nat) :
    b.width types ((.binary op a b : SourceExpr).width types cw) =
      (.binary op a b : SourceExpr).width types cw := by
  simp only [SourceExpr.width, SourceExpr.ty]
  omega

theorem SourceExpr.binary_left_context_sign (types : TypeEnv) (op : WordIR.BinOp)
    (a b : SourceExpr) (cs : Option Bool) :
    a.sign types (some ((.binary op a b : SourceExpr).sign types cs)) =
      (.binary op a b : SourceExpr).sign types cs := by
  simp [SourceExpr.sign, SourceExpr.ty, Bool.and_assoc]

theorem SourceExpr.binary_right_context_sign (types : TypeEnv) (op : WordIR.BinOp)
    (a b : SourceExpr) (cs : Option Bool) :
    b.sign types (some ((.binary op a b : SourceExpr).sign types cs)) =
      (.binary op a b : SourceExpr).sign types cs := by
  cases (a.ty types).signed <;> cases (b.ty types).signed <;>
    simp_all [SourceExpr.sign, SourceExpr.ty]

theorem SourceExpr.add_left_context_width (types : TypeEnv) (a b : SourceExpr) (cw : Nat) :
    a.width types ((.add a b : SourceExpr).width types cw) =
      (.add a b : SourceExpr).width types cw := binary_left_context_width types .add a b cw

theorem SourceExpr.add_right_context_width (types : TypeEnv) (a b : SourceExpr) (cw : Nat) :
    b.width types ((.add a b : SourceExpr).width types cw) =
      (.add a b : SourceExpr).width types cw := binary_right_context_width types .add a b cw

theorem SourceExpr.add_left_context_sign (types : TypeEnv) (a b : SourceExpr)
    (cs : Option Bool) :
    a.sign types (some ((.add a b : SourceExpr).sign types cs)) =
      (.add a b : SourceExpr).sign types cs := binary_left_context_sign types .add a b cs

theorem SourceExpr.add_right_context_sign (types : TypeEnv) (a b : SourceExpr)
    (cs : Option Bool) :
    b.sign types (some ((.add a b : SourceExpr).sign types cs)) =
      (.add a b : SourceExpr).sign types cs := binary_right_context_sign types .add a b cs

end LeanEDA.SourceSizing
