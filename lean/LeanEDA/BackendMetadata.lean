import LeanEDA.LoweringVerified

/-! Metadata preservation by the actual graph-emitting backend.  The observable
projection keeps every Circuit field other than nodes; hash sharing may change. -/
namespace LeanEDA.ResolverMetadata
open Backend Synth DagProofs BackendWordProofs LoweringCacheProofs
open BackendBitwiseProofs BackendShiftProofs BackendMultiplyProofs

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

structure CircuitMetadata (before after : Circuit) : Prop where
  name : after.name = before.name
  portOrder : after.portOrder = before.portOrder
  inputs : after.inputs = before.inputs
  outputs : after.outputs = before.outputs
  flops : after.flops = before.flops
  initialValues : after.initialValues = before.initialValues

theorem CircuitMetadata.refl (c : Circuit) : CircuitMetadata c c :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem CircuitMetadata.trans {a b c : Circuit}
    (ab : CircuitMetadata a b) (bc : CircuitMetadata b c) : CircuitMetadata a c :=
  ⟨bc.name.trans ab.name,bc.portOrder.trans ab.portOrder,bc.inputs.trans ab.inputs,
    bc.outputs.trans ab.outputs,bc.flops.trans ab.flops,
    bc.initialValues.trans ab.initialValues⟩

def metadata (c : Circuit) : Circuit := {c with nodes := #[]}

theorem metadata_iff (before after : Circuit) :
    metadata after = metadata before ↔ CircuitMetadata before after := by
  constructor
  · intro h
    exact ⟨by simpa only [metadata] using congrArg Circuit.name h,
      by simpa only [metadata] using congrArg Circuit.portOrder h,
      by simpa only [metadata] using congrArg Circuit.inputs h,
      by simpa only [metadata] using congrArg Circuit.outputs h,
      by simpa only [metadata] using congrArg Circuit.flops h,
      by simpa only [metadata] using congrArg Circuit.initialValues h⟩
  · intro h
    rcases h with ⟨hn,hp,hi,ho,hf,hv⟩
    cases before; cases after
    simp_all [metadata]

/-- Successful execution preserves a chosen state projection. -/
def Keeps {σ δ α : Type} (observe : σ → δ)
    (action : StateT σ (Except String) α) : Prop :=
  ∀ {before after : σ} {out : α}, action before = .ok (out,after) →
    observe after = observe before

theorem Keeps.pure (observe : σ → δ) (value : α) :
    Keeps observe (pure value) := by
  intro before after out run
  change Except.ok (value,before) = .ok (out,after) at run
  cases run
  rfl

theorem Keeps.get (observe : σ → δ) : Keeps observe (get : StateT σ (Except String) σ) := by
  intro before after out run
  change Except.ok (before,before) = .ok (out,after) at run
  cases run
  rfl

theorem Keeps.throw (observe : σ → δ) (message : String) :
    Keeps observe (throw message : StateT σ (Except String) α) := by
  intro before after out run
  contradiction

theorem Keeps.modify (observe : σ → δ) (f : σ → σ)
    (h : ∀ s, observe (f s) = observe s) :
    Keeps observe (modify f : StateT σ (Except String) PUnit) := by
  intro before after out run
  change Except.ok (PUnit.unit,f before) = .ok (out,after) at run
  cases run
  exact h _

theorem Keeps.bind (observe : σ → δ) (a : StateT σ (Except String) α)
    (b : α → StateT σ (Except String) β)
    (ha : Keeps observe a) (hb : ∀ value, Keeps observe (b value)) :
    Keeps observe (a >>= b) := by
  intro before after out run
  cases hr : a before with
  | error error =>
    simp only [Bind.bind, StateT.bind, hr, Except.bind] at run
    contradiction
  | ok result =>
    rcases result with ⟨value,mid⟩
    have hr' : b value mid = .ok (out,after) := by
      simpa [Bind.bind, StateT.bind, hr] using run
    exact (hb value hr').trans (ha hr)

theorem Keeps.map (observe : σ → δ) (f : α → β)
    (a : StateT σ (Except String) α) (ha : Keeps observe a) :
    Keeps observe (f <$> a) := by
  intro before after out run
  cases hr : a before with
  | error error =>
    simp only [Functor.map, StateT.map, hr, Functor.mapConst, Except.map] at run
    contradiction
  | ok result =>
    rcases result with ⟨value,mid⟩
    have he : (Except.ok (f value,mid) : Except String (β × σ)) = .ok (out,after) := by
      simpa only [Functor.map, StateT.map, hr, Except.map] using run
    cases he
    exact ha hr

theorem Keeps.foldlM (observe : σ → δ) (items : List α) (initial : β)
    (f : β → α → StateT σ (Except String) β)
    (hf : ∀ acc item, Keeps observe (f acc item)) :
    Keeps observe (items.foldlM f initial) := by
  induction items generalizing initial with
  | nil => exact Keeps.pure observe initial
  | cons item items ih =>
    rw [List.foldlM_cons]
    exact Keeps.bind observe _ _ (hf initial item) (fun next => ih next)

theorem Keeps.mapM (observe : σ → δ) (items : List α)
    (f : α → StateT σ (Except String) β) (hf : ∀ item, Keeps observe (f item)) :
    Keeps observe (items.mapM f) := by
  induction items with
  | nil => exact Keeps.pure observe []
  | cons item items ih =>
    rw [List.mapM_cons]
    exact Keeps.bind observe _ _ (hf item) (fun value => Keeps.map observe _ _ ih)

theorem Keeps.arrayMapM (observe : σ → δ) (items : Array α)
    (f : α → StateT σ (Except String) β) (hf : ∀ item, Keeps observe (f item)) :
    Keeps observe (items.mapM f) := by
  rw [Array.mapM_eq_mapM_toList]
  exact Keeps.map observe _ _ (Keeps.mapM observe _ f hf)

def builderMetadata (b : Builder) : Circuit := metadata b.circuit

theorem fresh_keeps (node : Node) : Keeps builderMetadata (fresh node) := by
  intro before after out run
  obtain ⟨rfl,rfl⟩ := fresh_success run
  rfl

theorem nand_keeps (a b : Wire) : Keeps builderMetadata (nand a b) := by
  unfold nand
  apply Keeps.bind _ _ _ (Keeps.get _)
  intro ctx
  split
  · exact Keeps.pure _ _
  · simp only [pure_bind]
    apply Keeps.bind _ _ _ (fresh_keeps _)
    intro value
    apply Keeps.bind
    · apply Keeps.modify
      intro b
      rfl
    · intro token
      exact Keeps.pure _ _

theorem emitTree_keeps (tree : Nand) : Keeps builderMetadata (emitTree tree) := by
  induction tree with
  | zero => exact Keeps.pure _ _
  | one => exact Keeps.pure _ _
  | var wire => exact Keeps.pure _ _
  | gate a b ha hb =>
    unfold emitTree
    exact Keeps.bind _ _ _ ha (fun x => Keeps.bind _ _ _ hb (fun y => nand_keeps x y))

theorem gate_keeps (expr : Expr) : Keeps builderMetadata (gate expr) :=
  emitTree_keeps _

theorem inv_keeps (a : Wire) : Keeps builderMetadata (inv a) := gate_keeps _
theorem and2_keeps (a b : Wire) : Keeps builderMetadata (and2 a b) := gate_keeps _
theorem or2_keeps (a b : Wire) : Keeps builderMetadata (or2 a b) := gate_keeps _
theorem xor2_keeps (a b : Wire) : Keeps builderMetadata (xor2 a b) := gate_keeps _
theorem mux_keeps (c a b : Wire) : Keeps builderMetadata (mux c a b) := gate_keeps _

theorem wordFullAdder_keeps (a b c : Wire) : Keeps builderMetadata (wordFullAdder a b c) := by
  unfold wordFullAdder
  exact Keeps.bind _ _ _ (gate_keeps _) (fun _ =>
    Keeps.bind _ _ _ (gate_keeps _) (fun _ => Keeps.pure _ _))

theorem wordLessStep_keeps (a b c : Wire) : Keeps builderMetadata (wordLessStep a b c) :=
  gate_keeps _

theorem rippleM_keeps (as bs : List Wire) (cin : Wire) :
    Keeps builderMetadata (BitPrograms.rippleM wordOps as bs cin) := by
  induction as generalizing bs cin with
  | nil => cases bs <;> exact Keeps.pure _ _
  | cons a as ih =>
    cases bs with
    | nil => exact Keeps.pure _ _
    | cons b bs =>
      unfold BitPrograms.rippleM
      apply Keeps.bind _ _ _ (wordFullAdder_keeps _ _ _)
      intro result
      rcases result with ⟨sum,next⟩
      apply Keeps.bind _ _ _ (ih bs next)
      intro result
      rcases result with ⟨tail,last⟩
      exact Keeps.pure _ _

theorem lessM_keeps (as bs : List Wire) (previous : Wire) :
    Keeps builderMetadata (BitPrograms.lessM wordOps as bs previous) := by
  induction as generalizing bs previous with
  | nil => cases bs <;> exact Keeps.pure _ _
  | cons a as ih =>
    cases bs with
    | nil => exact Keeps.pure _ _
    | cons b bs =>
      unfold BitPrograms.lessM
      exact Keeps.bind _ _ _ (wordLessStep_keeps _ _ _) (fun result => ih bs result)

theorem selectM_keeps (s : Wire) (as bs : List Wire) :
    Keeps builderMetadata (BitPrograms.selectM wordOps s as bs) := by
  induction as generalizing bs with
  | nil => cases bs <;> exact Keeps.pure _ _
  | cons a as ih =>
    cases bs with
    | nil => exact Keeps.pure _ _
    | cons b bs =>
      unfold BitPrograms.selectM
      exact Keeps.bind _ _ _ (mux_keeps _ _ _) (fun bit => Keeps.map _ _ _ (ih bs))

theorem unary_keeps (f : Wire → Build Wire)
    (hf : ∀ wire, Keeps builderMetadata (f wire)) (a : Bus) :
    Keeps builderMetadata (unary f a) :=
  Keeps.map _ _ _ (Keeps.arrayMapM _ _ f hf)

theorem binary_keeps (f : Wire → Wire → Build Wire)
    (hf : ∀ a b, Keeps builderMetadata (f a b)) (a b : Bus) :
    Keeps builderMetadata (binary f a b) := by
  unfold binary
  apply Keeps.bind _ _ _ (Keeps.arrayMapM _ _ _ (fun _ => hf _ _))
  intro value
  exact Keeps.pure _ _

theorem add_keeps (a b : Bus) (cin : Wire := 0) : Keeps builderMetadata (add a b cin) := by
  unfold add
  apply Keeps.bind _ _ _ (rippleM_keeps _ _ _)
  intro value
  exact Keeps.pure _ _

theorem sub_keeps (a b : Bus) : Keeps builderMetadata (sub a b) :=
  Keeps.bind _ _ _ (unary_keeps inv inv_keeps _) (fun _ => add_keeps _ _ _)

theorem less_keeps (a b : Bus) : Keeps builderMetadata (less a b) := lessM_keeps _ _ _

theorem select_keeps (s : Wire) (a b : Bus) : Keeps builderMetadata (select s a b) := by
  unfold select
  apply Keeps.bind _ _ _ (selectM_keeps _ _ _)
  intro value
  exact Keeps.pure _ _

theorem anyBit_keeps (a : Bus) : Keeps builderMetadata (anyBit a) := by
  unfold anyBit
  rw [← Array.foldlM_toList]
  exact Keeps.foldlM _ _ _ _ or2_keeps

theorem equal_keeps (a b : Bus) : Keeps builderMetadata (equal a b) :=
  Keeps.bind _ _ _ (binary_keeps xor2 xor2_keeps _ _) (fun bits =>
    Keeps.bind _ _ _ (anyBit_keeps bits) inv_keeps)

theorem multiply_keeps (a b : Bus) : Keeps builderMetadata (multiply a b) := by
  rw [multiply_eq_foldlM]
  apply Keeps.foldlM
  intro acc bit
  unfold multiplyStep multiplyRow
  apply Keeps.bind
  · apply Keeps.map
    apply Keeps.foldlM
    intro term index
    exact Keeps.map _ _ _ (and2_keeps _ _)
  · intro row
    exact add_keeps _ _ _

theorem shift_keeps (a b : Bus) (left : Bool) : Keeps builderMetadata (shift a b left) := by
  rw [shift_eq_foldlM]
  exact Keeps.foldlM _ _ _ _ (fun _ _ => select_keeps _ _ _)

theorem arithmeticShift_keeps (a b : Bus) : Keeps builderMetadata (arithmeticShift a b) := by
  rw [arithmeticShift_eq_foldlM]
  exact Keeps.foldlM _ _ _ _ (fun _ _ => select_keeps _ _ _)

theorem compileUnary_keeps (op : WordIR.UnaryOp) (width : Nat) (a : Bus) :
    Keeps builderMetadata (compileUnary op width a) := by
  cases op
  · exact unary_keeps inv inv_keeps a
  · exact sub_keeps _ _

theorem compileBinary_keeps (op : WordIR.BinOp) (a b : Bus) :
    Keeps builderMetadata (compileBinary op a b) := by
  cases op
  · exact add_keeps _ _ _
  · exact sub_keeps _ _
  · exact multiply_keeps _ _
  · exact binary_keeps and2 and2_keeps _ _
  · exact binary_keeps or2 or2_keeps _ _
  · exact binary_keeps xor2 xor2_keeps _ _

theorem compileShift_keeps (left arithmetic : Bool) (a b : Bus) :
    Keeps builderMetadata (compileShift left arithmetic a b) := by
  unfold compileShift
  split
  · exact arithmeticShift_keeps _ _
  · exact shift_keeps _ _ _

theorem compileCompare_keeps (op : WordIR.Compare) (signed : Bool) (a b : Bus) :
    Keeps builderMetadata (compileCompare op signed a b) := by
  unfold compileCompare
  dsimp only
  split
  · exact Keeps.bind _ _ _ (equal_keeps _ _) (fun _ => Keeps.pure _ _)
  · apply Keeps.bind _ _ _ (less_keeps _ _)
    intro lt
    split
    · exact Keeps.bind _ _ _ (xor2_keeps _ _) (fun different =>
        Keeps.bind _ _ _ (mux_keeps _ _ _) (fun _ => Keeps.pure _ _))
    · exact Keeps.bind _ _ _ (Keeps.pure _ _) (fun _ => Keeps.pure _ _)

theorem compileReduce_keeps (op : WordIR.Reduction) (a : Bus) :
    Keeps builderMetadata (compileReduce op a) := by
  rw [compileReduce_eq]
  apply Keeps.bind
  · rw [← Array.foldlM_toList]
    apply Keeps.foldlM
    intro acc wire
    cases op
    · exact and2_keeps _ _
    · exact or2_keeps _ _
    · exact xor2_keeps _ _
  · intro r
    exact Keeps.pure _ _

end LeanEDA.ResolverMetadata
