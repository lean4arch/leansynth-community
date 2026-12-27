import LeanEDA.WordRange

/-!
# Input-contract ranges and intrinsically valid incremental summaries

The input contract is explicit: a caller must prove its bounds for the relevant
input environment in semantic theorems. The cache's prefix relation is stored
as an erased proof, so a stale or forged numeric summary cannot be supplied.
Appending a Word changes only the index of the cache; refresh evaluates only
the missing array suffix. Both per-word values are computed before either
summary array is extended.
-/
namespace LeanEDA.WordInputRange
open WordRange

abbrev InputBounds := (width : Nat) → String → Nat
abbrev Analysis := WordRange.Analysis

def InputSound (env : (width : Nat) → String → BitVec width)
    (inputs : InputBounds) : Prop :=
  ∀ width name, (env width name).toNat < inputs width name

def fullDomain : InputBounds := fun width _ => 2^width

def evalExpr (inputs : InputBounds) (known : WordConstEval.KnownRefs) (refs : BoundRefs)
    (expr : WordIR.Expr width) : Nat :=
  let fallback := match expr with
    | .input width name => inputs width name
    | .ref width id => refs width id
    | .const value => value.toNat + 1
    | .unary .. => 2^width
    | .binary .band a b => min (evalExpr inputs known refs a) (evalExpr inputs known refs b)
    | .binary .. => 2^width
    | .resize signed a => resizeBound a.bitWidth width signed (evalExpr inputs known refs a)
    | .mux condition yes no =>
      match WordConstEval.evalExpr known condition with
      | some value => if value.toNat != 0 then evalExpr inputs known refs yes else evalExpr inputs known refs no
      | none => max (evalExpr inputs known refs yes) (evalExpr inputs known refs no)
    | .shift false false a _ => min (evalExpr inputs known refs a) (2^width)
    | .shift .. => 2^width
    | .compare .. | .reduce .. => 2^width
    | .concat hi lo => min
        ((evalExpr inputs known refs hi - 1) * 2^lo.bitWidth + evalExpr inputs known refs lo) (2^width)
    | .extract _ a => min (evalExpr inputs known refs a) (2^width)
  withConstant known expr fallback
termination_by structural expr

def evalStep (inputs : InputBounds) (analysis : Analysis) (word : WordIR.Word) : Analysis :=
  let knownValue := WordConstEval.evalExpr (WordConstEval.valuesRefs analysis.1) word.expr
  let upper := evalExpr inputs (WordConstEval.valuesRefs analysis.1)
    (boundsRefs analysis.2) word.expr
  (analysis.1.push (knownValue.map (fun value => ⟨word.width,value⟩)),
   analysis.2.push (word.width, upper))

def extend (inputs : InputBounds) (analysis : Analysis) (words : List WordIR.Word) : Analysis :=
  words.foldl (evalStep inputs) analysis

def evalWords (inputs : InputBounds) (words : Array WordIR.Word) : Analysis :=
  extend inputs (#[], #[]) words.toList

def upperBound (inputs : InputBounds) (words : Array WordIR.Word) (expr : WordIR.Expr width) : Nat :=
  let analysis := evalWords inputs words
  evalExpr inputs (WordConstEval.valuesRefs analysis.1) (boundsRefs analysis.2) expr

def indexSafe (inputs : InputBounds) (words : Array WordIR.Word)
    (baseWidth : Nat) (index : WordIR.Word) : Bool :=
  let upper := upperBound inputs words index.expr
  upper ≤ baseWidth && (!index.signed || upper ≤ 2^(index.width-1))

theorem extend_append (inputs : InputBounds) (analysis : Analysis) (front suffix : List WordIR.Word) :
    extend inputs analysis (front ++ suffix) = extend inputs (extend inputs analysis front) suffix := by
  simp only [extend, List.foldl_append]

theorem evalWords_append (inputs : InputBounds) (front suffix : Array WordIR.Word) :
    evalWords inputs (front ++ suffix) = extend inputs (evalWords inputs front) suffix.toList := by
  simp only [evalWords, Array.toList_append, extend_append]

structure Cache (inputs : InputBounds) (words : Array WordIR.Word) where
  processed : Nat
  analysis : Analysis
  processed_le : processed ≤ words.size
  exact : analysis = extend inputs (#[],#[]) (words.toList.take processed)

def Cache.empty (inputs : InputBounds) (words : Array WordIR.Word) : Cache inputs words :=
  ⟨0, (#[],#[]), Nat.zero_le _, by simp [extend]⟩

instance (inputs : InputBounds) (words : Array WordIR.Word) : Inhabited (Cache inputs words) :=
  ⟨Cache.empty inputs words⟩

/-- Append only the Word table. A later query extends the summary on demand. -/
def Cache.push {inputs : InputBounds} {words : Array WordIR.Word}
    (cache : Cache inputs words) (word : WordIR.Word) : Cache inputs (words.push word) :=
  ⟨cache.processed, cache.analysis, by simpa using Nat.le_trans cache.processed_le (Nat.le_succ _), by
    rw [Array.push_toList, List.take_append_of_le_length (by simpa using cache.processed_le)]
    exact cache.exact⟩

/-- Preserve a summary when any additional suffix is appended. -/
def Cache.weaken {inputs : InputBounds} {words : Array WordIR.Word}
    (cache : Cache inputs words) (suffix : Array WordIR.Word) : Cache inputs (words ++ suffix) :=
  ⟨cache.processed, cache.analysis, by simpa using Nat.le_trans cache.processed_le (Nat.le_add_right _ _), by
    rw [Array.toList_append, List.take_append_of_le_length (by simpa using cache.processed_le)]
    exact cache.exact⟩

def Cache.pending {inputs : InputBounds} {words : Array WordIR.Word}
    (cache : Cache inputs words) : Nat := words.size - cache.processed

theorem Cache.pending_toList {inputs : InputBounds} {words : Array WordIR.Word}
    (cache : Cache inputs words) :
    (words.extract cache.processed words.size).toList = words.toList.drop cache.processed := by
  rw [Array.toList_extract, List.extract_eq_drop_take]
  apply List.take_of_length_le
  simp

/-- Reuse a complete summary verbatim; otherwise evaluate just the new suffix. -/
def Cache.refresh {inputs : InputBounds} {words : Array WordIR.Word}
    (cache : Cache inputs words) : Cache inputs words :=
  if full : cache.processed = words.size then cache else
    ⟨words.size, extend inputs cache.analysis (words.extract cache.processed words.size).toList,
      Nat.le_refl _, by
        rw [cache.pending_toList, cache.exact, ← extend_append, List.take_append_drop]
        simp⟩

theorem Cache.refresh_processed {inputs : InputBounds} {words : Array WordIR.Word}
    (cache : Cache inputs words) : cache.refresh.processed = words.size := by
  simp only [Cache.refresh]
  split <;> simp_all

theorem Cache.refresh_exact {inputs : InputBounds} {words : Array WordIR.Word}
    (cache : Cache inputs words) : cache.refresh.analysis = evalWords inputs words := by
  rw [cache.refresh.exact, cache.refresh_processed]
  simp [evalWords]

theorem Cache.refresh_idempotent {inputs : InputBounds} {words : Array WordIR.Word}
    (cache : Cache inputs words) : cache.refresh.refresh = cache.refresh := by
  unfold Cache.refresh
  split
  · rename_i full
    simp [Cache.refresh, full]
  · simp [Cache.refresh]

def Cache.upperBound {inputs : InputBounds} {words : Array WordIR.Word}
    (cache : Cache inputs words) (expr : WordIR.Expr width) : Nat :=
  let ready := cache.refresh
  evalExpr inputs (WordConstEval.valuesRefs ready.analysis.1) (boundsRefs ready.analysis.2) expr

def Cache.indexSafe {inputs : InputBounds} {words : Array WordIR.Word}
    (cache : Cache inputs words) (baseWidth : Nat) (index : WordIR.Word) : Bool :=
  let upper := cache.upperBound index.expr
  upper ≤ baseWidth && (!index.signed || upper ≤ 2^(index.width-1))

theorem Cache.upperBound_eq {inputs : InputBounds} {words : Array WordIR.Word}
    (cache : Cache inputs words) (expr : WordIR.Expr width) :
    cache.upperBound expr = WordInputRange.upperBound inputs words expr := by
  simp only [Cache.upperBound, Cache.refresh_exact, WordInputRange.upperBound]

theorem Cache.indexSafe_eq {inputs : InputBounds} {words : Array WordIR.Word}
    (cache : Cache inputs words) (baseWidth : Nat) (index : WordIR.Word) :
    cache.indexSafe baseWidth index = WordInputRange.indexSafe inputs words baseWidth index := by
  simp only [Cache.indexSafe, Cache.upperBound_eq, WordInputRange.indexSafe]

end LeanEDA.WordInputRange
