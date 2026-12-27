import LeanEDA.LoweringCacheProofs

/-!
# A total, sequential semantics for the actual Word IR definition table

Each table node is evaluated once, in array order, into a dependently typed
word value. References read earlier values and check the stored width. The
soundness theorem constructs the `RefsConsistent` environment required by
lowering; it does not assume such an environment already exists.
-/
namespace LeanEDA.WordDagSemantics

open LoweringCacheProofs

structure WordValue where
  width : Nat
  value : BitVec width

def WordValue.atWidth (entry : WordValue) (width : Nat) : BitVec width :=
  if h : entry.width = width then h ▸ entry.value else 0

def valuesRefs (values : Array WordValue) : RefEnv := fun width id =>
  match values[id]? with
  | some entry => entry.atWidth width
  | none => 0

def evalStep (env : InputEnv) (values : Array WordValue) (word : WordIR.Word) : Array WordValue :=
  values.push ⟨word.width, word.expr.eval env (valuesRefs values)⟩

def evalWords (env : InputEnv) (words : Array WordIR.Word) : Array WordValue :=
  words.toList.foldl (evalStep env) #[]

def wordRefs (env : InputEnv) (words : Array WordIR.Word) : RefEnv :=
  valuesRefs (evalWords env words)

/-- Every reference points strictly below the given table position. -/
def RefsBelow (limit : Nat) : WordIR.Expr width → Prop
  | .input .. | .const .. => True
  | .ref _ id => id < limit
  | .unary _ a | .resize _ a | .reduce _ a | .extract _ a => RefsBelow limit a
  | .binary _ a b | .shift _ _ a b | .compare _ _ a b | .concat a b =>
    RefsBelow limit a ∧ RefsBelow limit b
  | .mux c a b => RefsBelow limit c ∧ RefsBelow limit a ∧ RefsBelow limit b

/-- In addition to acyclicity, a well-typed reference uses the declared width
    of the node stored at its index. -/
def WellTypedRefs (words : Array WordIR.Word) : WordIR.Expr width → Prop
  | .input .. | .const .. => True
  | .ref width id => ∃ node : WordIR.Word, words[id]? = some node ∧ node.width = width
  | .unary _ a | .resize _ a | .reduce _ a | .extract _ a => WellTypedRefs words a
  | .binary _ a b | .shift _ _ a b | .compare _ _ a b | .concat a b =>
    WellTypedRefs words a ∧ WellTypedRefs words b
  | .mux c a b => WellTypedRefs words c ∧ WellTypedRefs words a ∧ WellTypedRefs words b

def Topological (words : Array WordIR.Word) : Prop :=
  ∀ id node, words[id]? = some node → RefsBelow id node.expr

def WellFormed (words : Array WordIR.Word) : Prop :=
  Topological words ∧ ∀ (id : Nat) (node : WordIR.Word),
    words[id]? = some node → WellTypedRefs words node.expr

def refsBelowCheck (limit : Nat) : WordIR.Expr width → Bool
  | .input .. | .const .. => true
  | .ref _ id => decide (id < limit)
  | .unary _ a | .resize _ a | .reduce _ a | .extract _ a => refsBelowCheck limit a
  | .binary _ a b | .shift _ _ a b | .compare _ _ a b | .concat a b =>
    refsBelowCheck limit a && refsBelowCheck limit b
  | .mux c a b => refsBelowCheck limit c && refsBelowCheck limit a && refsBelowCheck limit b

theorem refsBelowCheck_true_iff {width : Nat} (limit : Nat) (expr : WordIR.Expr width) :
    refsBelowCheck limit expr = true ↔ RefsBelow limit expr := by
  induction expr <;> simp_all [refsBelowCheck, RefsBelow, and_assoc]

/-- A reducible finite checker, suitable for kernel `decide` certificates. -/
def checkTopological (words : Array WordIR.Word) : Bool :=
  words.toList.zipIdx.all fun (node, id) => refsBelowCheck id node.expr

theorem checkTopological_sound (words : Array WordIR.Word)
    (h : checkTopological words = true) : Topological words := by
  have hall := List.all_eq_true.mp h
  intro id node hn
  have hm : (node, id) ∈ words.toList.zipIdx :=
    List.mk_mem_zipIdx_iff_getElem?.mpr (by simpa using hn)
  exact (refsBelowCheck_true_iff id node.expr).mp (hall (node, id) hm)

theorem RefsBelow.mono {width a b : Nat} (expr : WordIR.Expr width)
    (hab : a ≤ b) (h : RefsBelow a expr) : RefsBelow b expr := by
  induction expr <;> simp_all [RefsBelow]
  all_goals omega

theorem eval_eq_of_refs_eq {width limit : Nat} (expr : WordIR.Expr width)
    (env : InputEnv) (before after : RefEnv)
    (hscope : RefsBelow limit expr)
    (h : ∀ width id, id < limit → before width id = after width id) :
    expr.eval env before = expr.eval env after := by
  induction expr <;> simp_all [RefsBelow, WordIR.Expr.eval]

theorem valuesRefs_push_old (values : Array WordValue) (entry : WordValue)
    (width id : Nat) (hi : id < values.size) :
    valuesRefs (values.push entry) width id = valuesRefs values width id := by
  simp [valuesRefs, Array.getElem?_push, Nat.ne_of_lt hi]

theorem valuesRefs_push_last (values : Array WordValue) (width : Nat) (value : BitVec width) :
    valuesRefs (values.push ⟨width, value⟩) width values.size = value := by
  simp [valuesRefs, WordValue.atWidth]

theorem Topological.empty : Topological #[] := by
  intro id node h
  simp at h

theorem Topological.push {words : Array WordIR.Word} (h : Topological words)
    (node : WordIR.Word) (hn : RefsBelow words.size node.expr) :
    Topological (words.push node) := by
  intro id value hv
  rw [Array.getElem?_push] at hv
  by_cases hi : id = words.size
  · subst id
    simp only [ite_true] at hv
    cases hv
    exact hn
  · rw [if_neg hi] at hv
    exact h id value hv

structure ValuesConsistent (env : InputEnv) (words : Array WordIR.Word)
    (values : Array WordValue) : Prop where
  size_eq : values.size = words.size
  refs : RefsConsistent words env (valuesRefs values)

theorem ValuesConsistent.empty (env : InputEnv) : ValuesConsistent env #[] #[] := by
  refine ⟨rfl, ?_⟩
  intro id node h
  simp at h

theorem ValuesConsistent.push {env : InputEnv} {words : Array WordIR.Word}
    {values : Array WordValue} (h : ValuesConsistent env words values)
    (ht : Topological words) (node : WordIR.Word) (hn : RefsBelow words.size node.expr) :
    ValuesConsistent env (words.push node) (evalStep env values node) := by
  have hsize := h.size_eq
  refine ⟨by simp [evalStep, h.size_eq], ?_⟩
  intro id oldNode hlookup
  rw [Array.getElem?_push] at hlookup
  by_cases hi : id = words.size
  · subst id
    simp only [ite_true] at hlookup
    cases hlookup
    rw [← h.size_eq]
    change valuesRefs (values.push ⟨node.width, node.expr.eval env (valuesRefs values)⟩)
      node.width values.size = node.expr.eval env (valuesRefs (evalStep env values node))
    rw [valuesRefs_push_last]
    apply eval_eq_of_refs_eq node.expr env _ _ hn
    intro width id hid
    exact (valuesRefs_push_old values _ width id (by omega)).symm
  · rw [if_neg hi] at hlookup
    have bound := word_lookup_bound hlookup
    calc
      valuesRefs (evalStep env values node) oldNode.width id =
          valuesRefs values oldNode.width id :=
        valuesRefs_push_old values _ _ _ (by omega)
      _ = oldNode.expr.eval env (valuesRefs values) := h.refs id oldNode hlookup
      _ = oldNode.expr.eval env (valuesRefs (evalStep env values node)) := by
        apply eval_eq_of_refs_eq oldNode.expr env _ _ (ht id oldNode hlookup)
        intro width reference hreference
        exact (valuesRefs_push_old values _ width reference (by omega)).symm

def OrderedFrom (offset : Nat) : List WordIR.Word → Prop
  | [] => True
  | node :: tail => RefsBelow offset node.expr ∧ OrderedFrom (offset + 1) tail

theorem orderedFrom_of_lookup (offset : Nat) (words : List WordIR.Word)
    (h : ∀ (id : Nat) (node : WordIR.Word), words[id]? = some node →
      RefsBelow (offset + id) node.expr) : OrderedFrom offset words := by
  induction words generalizing offset with
  | nil => trivial
  | cons node tail ih =>
    constructor
    · simpa using h 0 node (by rfl)
    · apply ih (offset + 1)
      intro id word hn
      have hh := h (id + 1) word (by simpa using hn)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

theorem orderedFrom_topological {words : Array WordIR.Word} (h : Topological words) :
    OrderedFrom 0 words.toList := by
  apply orderedFrom_of_lookup
  intro id node hn
  have hh := h id node (by simpa using hn)
  simpa using hh

theorem push_append_words (completed : Array WordIR.Word) (node : WordIR.Word)
    (tail : List WordIR.Word) :
    completed.push node ++ tail.toArray = completed ++ (node :: tail).toArray := by
  apply Array.toList_inj.mp
  simp [List.append_assoc]

/-- The sequential evaluator maintains consistency of every completed node. -/
theorem fold_consistent (env : InputEnv) (completed : Array WordIR.Word)
    (values : Array WordValue) (tail : List WordIR.Word)
    (hv : ValuesConsistent env completed values) (ht : Topological completed)
    (ho : OrderedFrom completed.size tail) :
    ValuesConsistent env (completed ++ tail.toArray) (tail.foldl (evalStep env) values) := by
  induction tail generalizing completed values with
  | nil => simpa using hv
  | cons node tail ih =>
    have next := hv.push ht node ho.1
    have ordered : OrderedFrom (completed.push node).size tail := by simpa using ho.2
    have result := ih (completed.push node) (evalStep env values node) next (ht.push node ho.1) ordered
    simpa only [List.foldl_cons, push_append_words] using result

theorem evalWords_consistent (env : InputEnv) (words : Array WordIR.Word)
    (ht : Topological words) : ValuesConsistent env words (evalWords env words) := by
  have h := fold_consistent env #[] #[] words.toList (ValuesConsistent.empty env)
    Topological.empty (orderedFrom_topological ht)
  simpa [evalWords] using h

/-- The reference environment used in lowering is constructed by the total
    sequential interpreter, for every finite acyclic Word IR table. -/
theorem wordRefs_consistent (env : InputEnv) (words : Array WordIR.Word)
    (ht : Topological words) : RefsConsistent words env (wordRefs env words) :=
  (evalWords_consistent env words ht).refs

theorem wellFormed_wordRefs_consistent (env : InputEnv) (words : Array WordIR.Word)
    (hw : WellFormed words) : RefsConsistent words env (wordRefs env words) :=
  wordRefs_consistent env words hw.1

theorem checked_wordRefs_consistent (env : InputEnv) (words : Array WordIR.Word)
    (h : checkTopological words = true) : RefsConsistent words env (wordRefs env words) :=
  wordRefs_consistent env words (checkTopological_sound words h)

end LeanEDA.WordDagSemantics
