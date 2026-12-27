import LeanEDA.Lut6

/-! Independent quality admission for LUT mapping. The structural metric is
computed from the actual published cells, rather than the optimizer's reference
counts or area estimates. Quality admission is separate from the source-cone
semantic certificate. Its theorems make no global optimality claim. -/
namespace LeanEDA.Lut6Quality
open Backend

abbrev DepthState := Array Nat × Nat

/-- One LUT contributes one level after its deepest listed input. The source
wire numbering is retained, so all original leaves begin at level zero. -/
def depthStep (state : DepthState) (cell : Lut6.Cell) : DepthState :=
  let level := 1 + cell.inputs.toList.foldl
    (fun previous wire => max previous (state.1[wire]?.getD 0)) 0
  (state.1.set! cell.output level, max state.2 level)

/-- Unit-delay structural LUT depth, including every actual returned cell.
Semantic admission separately requires ordered, available cut inputs. -/
def depth (circuit : Lut6.Circuit) : Nat :=
  (circuit.cells.toList.foldl depthStep
    (Array.replicate circuit.source.nodes.size 0,0)).2

/-- Concrete area is the number of actual returned LUT cells. Both bounds are
relative to the actual baseline object, not scalar claims from an optimizer. -/
def NotWorse (baseline candidate : Lut6.Circuit) : Prop :=
  candidate.cells.size ≤ baseline.cells.size ∧ depth candidate ≤ depth baseline

instance (baseline candidate : Lut6.Circuit) : Decidable (NotWorse baseline candidate) := by
  unfold NotWorse
  infer_instance

theorem NotWorse.refl (circuit : Lut6.Circuit) : NotWorse circuit circuit :=
  ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem NotWorse.trans {first second third : Lut6.Circuit}
    (left : NotWorse first second) (right : NotWorse second third) : NotWorse first third :=
  ⟨Nat.le_trans right.1 left.1,Nat.le_trans right.2 left.2⟩

structure Certified (baseline candidate : Lut6.Circuit) : Type where
  accepted : NotWorse baseline candidate

def certify (baseline candidate : Lut6.Circuit) : Except String (Certified baseline candidate) :=
  if accepted : NotWorse baseline candidate then .ok ⟨accepted⟩
  else .error "lut6 quality: actual LUT count or structural depth exceeds the baseline"

def check (baseline candidate : Lut6.Circuit) : Except String Unit := do
  let _ ← certify baseline candidate
  return ()

theorem check_sound {baseline candidate : Lut6.Circuit}
    (run : check baseline candidate = .ok ()) : NotWorse baseline candidate := by
  unfold check certify at run
  split at run
  · assumption
  · simp [bind,Except.bind] at run

/-- A quality regression retains the exact baseline. The source identity of
both alternatives is established by the mapper's production-call theorem. -/
def select (baseline candidate : Lut6.Circuit) : Lut6.Circuit :=
  if NotWorse baseline candidate then candidate else baseline

theorem select_notWorse (baseline candidate : Lut6.Circuit) :
    NotWorse baseline (select baseline candidate) := by
  unfold select
  split
  · assumption
  · exact NotWorse.refl baseline

theorem select_eq_baseline_or_candidate (baseline candidate : Lut6.Circuit) :
    select baseline candidate = baseline ∨ select baseline candidate = candidate := by
  unfold select
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem select_of_notWorse {baseline candidate : Lut6.Circuit}
    (accepted : NotWorse baseline candidate) : select baseline candidate = candidate := by
  simp only [select,if_pos accepted]

theorem select_of_regression {baseline candidate : Lut6.Circuit}
    (rejected : ¬ NotWorse baseline candidate) : select baseline candidate = baseline := by
  simp only [select,if_neg rejected]

theorem select_source {baseline candidate : Lut6.Circuit}
    (same : candidate.source = baseline.source) :
    (select baseline candidate).source = baseline.source := by
  unfold select
  split
  · exact same
  · rfl

theorem select_cells_le (baseline candidate : Lut6.Circuit) :
    (select baseline candidate).cells.size ≤ baseline.cells.size :=
  (select_notWorse baseline candidate).1

theorem select_depth_le (baseline candidate : Lut6.Circuit) :
    depth (select baseline candidate) ≤ depth baseline :=
  (select_notWorse baseline candidate).2

theorem select_idempotent (baseline candidate : Lut6.Circuit) :
    select baseline (select baseline candidate) = select baseline candidate :=
  select_of_notWorse (select_notWorse baseline candidate)

theorem depth_empty (source : Backend.Circuit) : depth ⟨source,#[]⟩ = 0 := rfl

theorem depthStep_monotone (state : DepthState) (cell : Lut6.Cell) :
    state.2 ≤ (depthStep state cell).2 := Nat.le_max_left _ _

end LeanEDA.Lut6Quality
