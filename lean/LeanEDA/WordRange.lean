import LeanEDA.WordConstEval

/-!
# Conservative unsigned ranges for the actual Word IR

Every bound is an exclusive natural upper bound. A missing or width-mismatched
reference has the full bitvector range, never an assumed input value. Known
constants reuse `WordConstEval`; the two summaries are folded in the same
sequential order as the Word definition table.

The structural transfers retain useful bounds through AND, conversions, MUX,
concatenation, extraction and logical right shift. Other nonconstant operations
keep their full width range. This is an over-approximation, not a complete range
solver. Soundness and the strict index predicate are proved in WordRangeProofs.
-/
namespace LeanEDA.WordRange

abbrev Bounds := Array (Nat × Nat)
abbrev BoundRefs := (width : Nat) → Nat → Nat
abbrev Analysis := WordConstEval.KnownValues × Bounds

def boundsRefs (bounds : Bounds) : BoundRefs := fun width id =>
  match bounds[id]? with
  | some (entryWidth, upper) => if entryWidth = width then upper else 2^width
  | none => 2^width

def withConstant (known : WordConstEval.KnownRefs) (expr : WordIR.Expr width)
    (fallback : Nat) : Nat :=
  match WordConstEval.evalExpr known expr with
  | some value => value.toNat + 1
  | none => fallback

/-- A narrowing conversion always keeps low bits. Signed widening may retain
an unsigned bound only when its entire source range is nonnegative. -/
def resizeBound (source target : Nat) (signed : Bool) (upper : Nat) : Nat :=
  if !signed || target ≤ source || upper ≤ 2^(source-1) then
    min upper (2^target)
  else 2^target

def evalExpr (known : WordConstEval.KnownRefs) (refs : BoundRefs)
    (expr : WordIR.Expr width) : Nat :=
  let fallback := match expr with
    | .input .. => 2^width
    | .ref width id => refs width id
    | .const value => value.toNat + 1
    | .unary .. => 2^width
    | .binary .band a b => min (evalExpr known refs a) (evalExpr known refs b)
    | .binary .. => 2^width
    | .resize signed a => resizeBound a.bitWidth width signed (evalExpr known refs a)
    | .mux condition yes no =>
      match WordConstEval.evalExpr known condition with
      | some value => if value.toNat != 0 then evalExpr known refs yes else evalExpr known refs no
      | none => max (evalExpr known refs yes) (evalExpr known refs no)
    | .shift false false a _ => min (evalExpr known refs a) (2^width)
    | .shift .. => 2^width
    | .compare .. | .reduce .. => 2^width
    | .concat hi lo => min
        ((evalExpr known refs hi - 1) * 2^lo.bitWidth + evalExpr known refs lo) (2^width)
    | .extract _ a => min (evalExpr known refs a) (2^width)
  withConstant known expr fallback
termination_by structural expr

def evalStep (analysis : Analysis) (word : WordIR.Word) : Analysis :=
  (WordConstEval.evalStep analysis.1 word,
   analysis.2.push (word.width,
     evalExpr (WordConstEval.valuesRefs analysis.1) (boundsRefs analysis.2) word.expr))

def evalWords (words : Array WordIR.Word) : Analysis :=
  words.toList.foldl evalStep (#[], #[])

def upperBound (words : Array WordIR.Word) (expr : WordIR.Expr width) : Nat :=
  let analysis := evalWords words
  evalExpr (WordConstEval.valuesRefs analysis.1) (boundsRefs analysis.2) expr

/-- A successful strict check excludes unsigned overflow of the selected base
and, for a signed address, every negative bit pattern. -/
def indexSafe (words : Array WordIR.Word) (baseWidth : Nat) (index : WordIR.Word) : Bool :=
  let upper := upperBound words index.expr
  upper ≤ baseWidth && (!index.signed || upper ≤ 2^(index.width-1))

end LeanEDA.WordRange
