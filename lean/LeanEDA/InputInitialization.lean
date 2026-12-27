import LeanEDA.InitializationMaps

/-! Exact allocation and positional input semantics of the production initializer.
The input specification is formed from original input-array slices, not from
generated combinational gates. -/
namespace LeanEDA.InputInitialization
open Backend Synth Elab DagProofs BackendWordProofs BackendBusProofs
open LoweringCacheProofs LoweringProofs ContextExtensionProofs DynamicLoweringProofs
open SourceSizing ContextualNormalizeProofs

/-- Independent positional primary-input slice, least-significant bit first. -/
def inputSlice (inputs : Array Bool) (offset width : Nat) : BitVec width :=
  (BitVec.ofBoolListLE ((List.range width).map
    (fun i => inputs[offset+i]?.getD false))).setWidth width

/-- Contiguous wire numbers in least-significant-bit order. -/
def wireRange (start count : Nat) : Array Wire := (List.range' start count).toArray

def inputNodes (name : String) (first count : Nat) : Array Node :=
  ((List.range' first count).map (Node.input name)).toArray

def addInputNodes (ctx : Context) (name : String) (first count : Nat) : Context :=
  {ctx with builder := {ctx.builder with circuit := {ctx.builder.circuit with
    nodes := ctx.builder.circuit.nodes ++ inputNodes name first count}}}

@[simp] theorem wireRange_size (start count : Nat) : (wireRange start count).size = count := by
  simp [wireRange]
@[simp] theorem inputNodes_size (name : String) (first count : Nat) :
    (inputNodes name first count).size = count := by simp [inputNodes]
@[simp] theorem addInputNodes_size (ctx : Context) (name : String) (first count : Nat) :
    (addInputNodes ctx name first count).builder.circuit.nodes.size =
      ctx.builder.circuit.nodes.size + count := by simp [addInputNodes]

private theorem append_range_succ (xs : Array Nat) (start count : Nat) :
    xs.push start ++ wireRange (start+1) count = xs ++ wireRange start (count+1) := by
  apply Array.toList_inj.mp
  simp [wireRange, List.range'_succ, List.append_assoc]

private theorem append_inputs_succ (ctx : Context) (name : String) (first count : Nat) :
    addInputNodes {ctx with builder := pushed ctx.builder (.input name first)}
      name (first+1) count = addInputNodes ctx name first (count+1) := by
  simp only [addInputNodes, pushed]
  congr 3
  apply Array.toList_inj.mp
  simp [inputNodes, List.range'_succ, List.append_assoc]

/-- A successful real bit-allocation call returns the contiguous new wires and
appends exactly the corresponding input nodes, preserving every other field. -/
theorem allocateInputBits_success (name : String) (count first : Nat) (bits : Array Wire)
    {before after : Context} {out : Array Wire}
    (run : allocateInputBits name count first bits before = .ok (out,after)) :
    out = bits ++ wireRange before.builder.circuit.nodes.size count ∧
      after = addInputNodes before name first count := by
  induction count generalizing before after out first bits with
  | zero =>
    change Except.ok (bits,before) = Except.ok (out,after) at run
    cases run
    simp [wireRange, addInputNodes, inputNodes]
  | succ count ih =>
    simp only [allocateInputBits] at run
    obtain ⟨wire,mid,hfresh,hrest⟩ := bind_success _ _ run
    obtain ⟨builder,hbuild,rfl⟩ := liftBuild_success _ hfresh
    obtain ⟨rfl,rfl⟩ := fresh_success hbuild
    obtain ⟨hout,hafter⟩ := ih (first+1) (bits.push before.builder.circuit.nodes.size) hrest
    constructor
    · rw [hout]
      simpa only [pushed, Array.size_push] using append_range_succ bits before.builder.circuit.nodes.size count
    · rw [hafter]
      exact append_inputs_succ before name first count

/-- The existing million-node budget is sufficient for input-bit allocation. -/
theorem allocateInputBits_of_budget (name : String) (count first : Nat) (bits : Array Wire)
    (before : Context) (budget : before.builder.circuit.nodes.size + count ≤ 1000000) :
    allocateInputBits name count first bits before =
      .ok (bits ++ wireRange before.builder.circuit.nodes.size count,
        addInputNodes before name first count) := by
  induction count generalizing before first bits with
  | zero => simp [allocateInputBits, state_pure_run, wireRange, addInputNodes, inputNodes]
  | succ count ih =>
    have hb : ¬ before.builder.circuit.nodes.size ≥ 1000000 := by omega
    simp only [allocateInputBits, state_bind_run, liftBuild_run, fresh_run, hb, if_false]
    have hbudget : (pushed before.builder (.input name first)).circuit.nodes.size + count ≤ 1000000 := by
      simp only [pushed, Array.size_push]
      omega
    rw [ih (first+1) (bits.push before.builder.circuit.nodes.size)
      {before with builder := pushed before.builder (.input name first)} hbudget]
    rw [append_inputs_succ]
    simp only [pushed, Array.size_push, append_range_succ]

/-- Pure publication of a primary-input bus; no source expression is evaluated. -/
def publishInput (ctx : Context) (name : String) (bits : Array Wire) : Context :=
  let bus := Bus.ofArray bits
  let builder := {ctx.builder with circuit := {ctx.builder.circuit with
    inputs := ctx.builder.circuit.inputs.push ⟨name,bus⟩}}
  {ctx with values := ctx.values.insert name bus, builder := builder}

/-- Independent structural layout in declaration order, with last-write map behavior. -/
def layoutInputs : List Signal → Context → Context
  | [], ctx => ctx
  | d :: rest, ctx =>
    if d.dir == some .input then
      layoutInputs rest (publishInput (addInputNodes ctx d.name 0 d.width) d.name
        (wireRange ctx.builder.circuit.nodes.size d.width))
    else layoutInputs rest ctx

def inputBitCount : List Signal → Nat
  | [] => 0
  | d :: rest => (if d.dir == some .input then d.width else 0) + inputBitCount rest

/-- The successful production input loop has exactly its pure structural layout. -/
theorem allocateInputs_success (signals : List Signal) {before after : Context}
    (run : allocateInputs signals before = .ok ((),after)) :
    after = layoutInputs signals before := by
  induction signals generalizing before after with
  | nil =>
    change Except.ok ((),before) = Except.ok ((),after) at run
    cases run
    rfl
  | cons d rest ih =>
    by_cases hd : d.dir == some .input
    · simp only [allocateInputs, hd, if_true, state_bind_run] at run
      cases ha : allocateInputBits d.name d.width 0 #[] before with
      | error error => simp [ha] at run
      | ok result =>
        rcases result with ⟨bits,mid⟩
        rw [ha] at run
        obtain ⟨hbits,hmid⟩ := allocateInputBits_success d.name d.width 0 #[] ha
        subst bits mid
        simp only [state_modify_run, state_bind_run, liftBuild_run, run_modify] at run
        have h := ih run
        simpa [layoutInputs, hd, publishInput] using h
    · simp only [allocateInputs, hd, if_false, state_bind_run, state_pure_run] at run
      simpa [layoutInputs, hd] using ih run

@[simp] theorem layoutInputs_size (signals : List Signal) (ctx : Context) :
    (layoutInputs signals ctx).builder.circuit.nodes.size =
      ctx.builder.circuit.nodes.size + inputBitCount signals := by
  induction signals generalizing ctx with
  | nil => simp [layoutInputs, inputBitCount]
  | cons d rest ih =>
    by_cases hd : d.dir == some .input <;>
      simp [layoutInputs, inputBitCount, hd, ih, publishInput, Nat.add_assoc]

/-- Input initialization succeeds whenever its node allocation fits the existing budget. -/
theorem allocateInputs_of_budget (signals : List Signal) (ctx : Context)
    (budget : ctx.builder.circuit.nodes.size + inputBitCount signals ≤ 1000000) :
    allocateInputs signals ctx = .ok ((),layoutInputs signals ctx) := by
  induction signals generalizing ctx with
  | nil => rfl
  | cons d rest ih =>
    by_cases hd : d.dir == some .input
    · have hb : ctx.builder.circuit.nodes.size + d.width ≤ 1000000 := by
        simp [inputBitCount, hd] at budget
        omega
      simp only [allocateInputs, hd, if_true, state_bind_run,
        allocateInputBits_of_budget d.name d.width 0 #[] ctx hb,
        state_modify_run, liftBuild_run, run_modify]
      have hr : (publishInput (addInputNodes ctx d.name 0 d.width) d.name
          (wireRange ctx.builder.circuit.nodes.size d.width)).builder.circuit.nodes.size +
          inputBitCount rest ≤ 1000000 := by
        simpa [publishInput, inputBitCount, hd, Nat.add_assoc] using budget
      simpa [layoutInputs, hd, publishInput] using ih
        (publishInput (addInputNodes ctx d.name 0 d.width) d.name
          (wireRange ctx.builder.circuit.nodes.size d.width)) hr
    · simp only [allocateInputs, hd, if_false, state_bind_run, state_pure_run]
      simpa [layoutInputs, hd] using ih ctx (by simpa [inputBitCount, hd] using budget)

def namedContext (ctx : Context) : Context :=
  {ctx with builder := {ctx.builder with circuit := {ctx.builder.circuit with name := ctx.design.name}}}

def inputContext (design : Design) (options : Synth.Options := {}) : Context :=
  layoutInputs design.signals.toList (namedContext (initialContext design options))

theorem initializeDesign_success {before after : Context}
    (run : initializeDesign before = .ok ((),after)) :
    after = layoutInputs before.design.signals.toList (namedContext before) := by
  simp only [initializeDesign, state_bind_run, state_get_run, state_modify_run] at run
  exact allocateInputs_success _ run

theorem initializeDesign_of_budget (design : Design) (options : Synth.Options)
    (budget : 2 + inputBitCount design.signals.toList ≤ 1000000) :
    initializeDesign (initialContext design options) = .ok ((),inputContext design options) := by
  simp only [initializeDesign, state_bind_run, state_get_run, state_modify_run]
  exact allocateInputs_of_budget _ _ budget

/-- Input allocation changes only graph/input-port metadata and input bindings. -/
structure InitFrame (before after : Context) : Prop where
  source : SourceFrame before after
  words : after.words = before.words
  lowered : after.lowered = before.lowered
  typeCache : after.typeCache = before.typeCache
  wordCache : after.wordCache = before.wordCache
  visiting : after.visiting = before.visiting
  wordNodes : after.wordNodes = before.wordNodes
  undefBits : after.undefBits = before.undefBits

theorem InitFrame.refl (ctx : Context) : InitFrame ctx ctx :=
  ⟨SourceFrame.refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem InitFrame.trans {a b c : Context} (ab : InitFrame a b) (bc : InitFrame b c) :
    InitFrame a c :=
  ⟨ab.source.trans bc.source,bc.words.trans ab.words,bc.lowered.trans ab.lowered,
    bc.typeCache.trans ab.typeCache,bc.wordCache.trans ab.wordCache,
    bc.visiting.trans ab.visiting,bc.wordNodes.trans ab.wordNodes,bc.undefBits.trans ab.undefBits⟩

theorem layoutInputs_frame (signals : List Signal) (ctx : Context) :
    InitFrame ctx (layoutInputs signals ctx) := by
  induction signals generalizing ctx with
  | nil => exact InitFrame.refl _
  | cons d rest ih =>
    by_cases hd : d.dir == some .input
    · simp only [layoutInputs, hd, if_true]
      exact (show InitFrame ctx (publishInput (addInputNodes ctx d.name 0 d.width) d.name
        (wireRange ctx.builder.circuit.nodes.size d.width)) from
          ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩).trans (ih _)
    · simpa [layoutInputs, hd] using ih ctx

theorem inputContext_frame (design : Design) (options : Synth.Options) :
    InitFrame (initialContext design options) (inputContext design options) :=
  (show InitFrame (initialContext design options) (namedContext (initialContext design options)) from
    ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩).trans
      (layoutInputs_frame design.signals.toList _)

private theorem good_metadata {before after : Builder} (h : Good before)
    (nodes : after.circuit.nodes = before.circuit.nodes) (sharing : after.sharing = before.sharing) :
    Good after := by
  constructor
  · simpa [nodes] using h.zero
  · simpa [nodes] using h.one
  · simpa [nodes] using h.topological
  · intro key wire hw
    rw [sharing] at hw
    rw [nodes]
    exact h.sharing key wire hw

theorem addInputNodes_good (ctx : Context) (name : String) (first count : Nat)
    (good : Good ctx.builder) : Good (addInputNodes ctx name first count).builder := by
  induction count generalizing ctx first with
  | zero => simpa [addInputNodes, inputNodes] using good
  | succ count ih =>
    rw [← append_inputs_succ]
    exact ih _ _ (good_push good (.input name first) trivial)

theorem layoutInputs_good (signals : List Signal) (ctx : Context)
    (good : Good ctx.builder) : Good (layoutInputs signals ctx).builder := by
  induction signals generalizing ctx with
  | nil => exact good
  | cons d rest ih =>
    by_cases hd : d.dir == some .input
    · simp only [layoutInputs, hd, if_true]
      exact ih _ (good_metadata (addInputNodes_good ctx d.name 0 d.width good) rfl rfl)
    · simpa [layoutInputs, hd] using ih ctx good

theorem inputContext_good (design : Design) (options : Synth.Options) :
    Good (inputContext design options).builder :=
  layoutInputs_good _ _ (good_metadata good_empty rfl rfl)

theorem inputContext_normInv (design : Design) (options : Synth.Options)
    (types : TypeEnv) (env : InputEnv) : NormInv types env (inputContext design options) := by
  apply NormInv.empty
  · exact (inputContext_frame design options).typeCache
  · exact (inputContext_frame design options).wordCache

theorem initializeDesign_frame {before after : Context}
    (run : initializeDesign before = .ok ((),after)) : InitFrame before after := by
  rw [initializeDesign_success run]
  exact (show InitFrame before (namedContext before) from
    ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩).trans (layoutInputs_frame _ _)

end LeanEDA.InputInitialization
