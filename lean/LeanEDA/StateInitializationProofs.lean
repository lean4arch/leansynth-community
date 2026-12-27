import LeanEDA.StateInitialization

/-! Correctness of the actual current-state allocator. All current-state
values come from the supplied state vector, independently of next-state RHSs.
The later sequential compilation phase owns reset and initial metadata. -/
namespace LeanEDA.StateInitialization
open Backend Synth Elab DagProofs BackendWordProofs BackendBusProofs
open LoweringCacheProofs LoweringProofs ContextExtensionProofs DynamicLoweringProofs
open SourceSizing ContextualNormalizeProofs InputInitialization InputEvaluation
open InitializationMaps ResolverMetadata InitialInterfaceProofs

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private theorem append_range_succ (xs : Array Nat) (start count : Nat) :
    xs.push start ++ wireRange (start+1) count = xs ++ wireRange start (count+1) := by
  apply Array.toList_inj.mp
  simp [wireRange,List.range'_succ,List.append_assoc]

theorem allocateStateBits_success (name : String) (count first : Nat) (bits : Array Wire)
    {before after : Context} {out : Array Wire}
    (run : allocateStateBits name count first bits before = .ok (out,after)) :
    out = bits ++ wireRange before.builder.circuit.nodes.size count ∧
      after = addStateNodes before name first count := by
  induction count generalizing before after out first bits with
  | zero =>
    change Except.ok (bits,before) = Except.ok (out,after) at run
    cases run
    simp [wireRange,addStateNodes,stateNodes]
  | succ count ih =>
    simp only [allocateStateBits] at run
    obtain ⟨wire,mid,hfresh,hrest⟩ := bind_success _ _ run
    obtain ⟨builder,hbuild,rfl⟩ := liftBuild_success _ hfresh
    obtain ⟨rfl,rfl⟩ := fresh_success hbuild
    obtain ⟨hout,hafter⟩ := ih (first+1) (bits.push before.builder.circuit.nodes.size) hrest
    constructor
    · rw [hout]
      simpa only [pushed,Array.size_push] using
        append_range_succ bits before.builder.circuit.nodes.size count
    · rw [hafter]
      exact append_stateNodes_succ before name first count

theorem allocateStateBits_of_budget (name : String) (count first : Nat) (bits : Array Wire)
    (before : Context) (budget : before.builder.circuit.nodes.size+count ≤ 1000000) :
    allocateStateBits name count first bits before =
      .ok (bits ++ wireRange before.builder.circuit.nodes.size count,
        addStateNodes before name first count) := by
  induction count generalizing before first bits with
  | zero => simp [allocateStateBits,state_pure_run,wireRange,addStateNodes,stateNodes]
  | succ count ih =>
    have hb : ¬ before.builder.circuit.nodes.size ≥ 1000000 := by omega
    simp only [allocateStateBits,state_bind_run,liftBuild_run,fresh_run,hb,if_false]
    have hbudget : (pushed before.builder (.state name first)).circuit.nodes.size+count ≤ 1000000 := by
      simp only [pushed,Array.size_push]
      omega
    rw [ih (first+1) (bits.push before.builder.circuit.nodes.size)
      {before with builder := pushed before.builder (.state name first)} hbudget]
    rw [append_stateNodes_succ]
    simp only [pushed,Array.size_push,append_range_succ]

theorem decl_success (name : String) {before after : Context} {declaration : Signal}
    (run : decl name before = .ok (declaration,after)) :
    after = before ∧ before.declarations[name]? = some declaration := by
  simp only [decl,state_bind_run,state_get_run] at run
  cases lookup : before.declarations[name]? with
  | none => simp only [lookup,state_throw_run] at run; contradiction
  | some d =>
    simp only [lookup,state_pure_run] at run
    cases run
    exact ⟨rfl,rfl⟩

theorem layoutStateSignals_frame (signals : List Signal) (ctx : Context) :
    InitFrame ctx (layoutStateSignals signals ctx) := by
  induction signals generalizing ctx with
  | nil => exact InitFrame.refl _
  | cons d rest ih =>
    exact (show InitFrame ctx
      (publishState (addStateNodes ctx d.name 0 d.width) d.name
        (wireRange ctx.builder.circuit.nodes.size d.width)) from
        ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩).trans (ih _)

theorem allocateStates_success (equations : List Equation) {before after : Context}
    (run : allocateStates equations before = .ok ((),after)) :
    after = layoutStates equations before := by
  induction equations generalizing before after with
  | nil =>
    change Except.ok ((),before) = Except.ok ((),after) at run
    cases run
    rfl
  | cons equation rest ih =>
    by_cases clocked : equation.clock.isSome
    · simp only [allocateStates,clocked,if_true] at run
      obtain ⟨d,declared,hdecl,restRun⟩ := bind_success _ _ run
      obtain ⟨rfl,lookup⟩ := decl_success equation.name hdecl
      obtain ⟨bits,allocated,hbits,restRun⟩ := bind_success _ _ restRun
      obtain ⟨rfl,rfl⟩ := allocateStateBits_success d.name d.width 0 #[] hbits
      simp only [state_bind_run,state_modify_run] at restRun
      have result := ih restRun
      simpa [layoutStates,stateSignals,List.filterMap_cons,clocked,lookup,
        layoutStateSignals,publishState,addStateNodes] using result
    · simp only [allocateStates,clocked,if_false,state_bind_run,state_pure_run] at run
      simpa [layoutStates,stateSignals,List.filterMap_cons,clocked] using ih run

theorem allocateStates_frame (equations : List Equation) {before after : Context}
    (run : allocateStates equations before = .ok ((),after)) : InitFrame before after := by
  rw [allocateStates_success equations run]
  exact layoutStateSignals_frame _ _

theorem addStateNodes_prefix (ctx : Context) (name : String) (first count : Nat) :
    ContextPrefix ctx (addStateNodes ctx name first count) := by
  refine ⟨⟨by simp [addStateNodes],?_⟩,WordPrefix.refl _⟩
  intro i hi
  exact Array.getElem?_append_left hi

theorem publishState_prefix (ctx : Context) (name : String) (bits : Array Wire) :
    ContextPrefix ctx (publishState ctx name bits) := ⟨Prefix.refl _,WordPrefix.refl _⟩

theorem layoutStateSignals_prefix (signals : List Signal) (ctx : Context) :
    ContextPrefix ctx (layoutStateSignals signals ctx) := by
  induction signals generalizing ctx with
  | nil => exact ContextPrefix.refl _
  | cons d rest ih =>
    exact ((addStateNodes_prefix ctx d.name 0 d.width).trans
      (publishState_prefix _ d.name _)).trans (ih _)

theorem layoutStateSignals_metadata (signals : List Signal) (ctx : Context) :
    CircuitMetadata ctx.builder.circuit (layoutStateSignals signals ctx).builder.circuit := by
  induction signals generalizing ctx with
  | nil => exact CircuitMetadata.refl _
  | cons d rest ih => exact (show CircuitMetadata ctx.builder.circuit
      (publishState (addStateNodes ctx d.name 0 d.width) d.name
        (wireRange ctx.builder.circuit.nodes.size d.width)).builder.circuit from
      ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩).trans (ih _)

@[simp] theorem layoutStateSignals_size (signals : List Signal) (ctx : Context) :
    (layoutStateSignals signals ctx).builder.circuit.nodes.size =
      ctx.builder.circuit.nodes.size + stateBitCount signals := by
  induction signals generalizing ctx with
  | nil => simp [layoutStateSignals,stateBitCount]
  | cons d rest ih =>
    simp [layoutStateSignals,ih,publishState,stateBitCount,Nat.add_assoc]

@[simp] theorem layoutStateSignals_stateCount (signals : List Signal) (ctx : Context) :
    stateCount (layoutStateSignals signals ctx).builder.circuit.nodes =
      stateCount ctx.builder.circuit.nodes + stateBitCount signals := by
  induction signals generalizing ctx with
  | nil => simp [layoutStateSignals,stateBitCount]
  | cons d rest ih =>
    simp only [layoutStateSignals,ih,publishState,stateCount_addStateNodes,
      stateBitCount,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem addStateNodes_good (ctx : Context) (name : String) (first count : Nat)
    (good : Good ctx.builder) : Good (addStateNodes ctx name first count).builder := by
  induction count generalizing ctx first with
  | zero => simpa [addStateNodes,stateNodes] using good
  | succ count ih =>
    rw [← append_stateNodes_succ]
    exact ih _ _ (good_push good (.state name first) trivial)

theorem dynamicInv_addStateNodes {inputs states : Array Bool} {env : InputEnv} {ctx : Context}
    (inv : DynamicInv inputs states env ctx) (name : String) (first count : Nat) :
    DynamicInv inputs states env (addStateNodes ctx name first count) :=
  inv.extend (addStateNodes_prefix ctx name first count) inv.topological
    (addStateNodes_good ctx name first count inv.cache.builder) rfl rfl

theorem dynamicInv_publishState {inputs states : Array Bool} {env : InputEnv} {ctx : Context}
    (inv : DynamicInv inputs states env ctx) (name : String) (bits : Array Wire)
    (meaning : BusDenotes inputs states ctx bits.size (Bus.ofArray bits) (env bits.size name)) :
    DynamicInv inputs states env (publishState ctx name bits) := by
  refine ⟨inv.topological,
    inv.cache.of_prefix (publishState_prefix _ _ _) inv.cache.builder rfl,?_⟩
  intro key bus lookup
  change (ctx.values.insert name (Bus.ofArray bits))[key]? = some bus at lookup
  by_cases same : name = key
  · subst key
    simp only [Std.HashMap.getElem?_insert_self] at lookup
    cases lookup
    exact meaning.of_prefix (publishState_prefix _ _ _)
  · have old : ctx.values[key]? = some bus := by
      simpa only [Std.HashMap.getElem?_insert,beq_iff_eq,same,if_false] using lookup
    exact (inv.bindings key bus old).of_prefix (publishState_prefix _ _ _)

theorem layoutStateSignals_dynamicInv (signals : List Signal) (ctx : Context)
    (inputs states : Array Bool) (env : InputEnv)
    (inv : DynamicInv inputs states env ctx)
    (agree : StatesAgree states env signals (stateCount ctx.builder.circuit.nodes)) :
    DynamicInv inputs states env (layoutStateSignals signals ctx) := by
  induction signals generalizing ctx with
  | nil => exact inv
  | cons d rest ih =>
    obtain ⟨value,restAgree⟩ := agree
    let mid := addStateNodes ctx d.name 0 d.width
    let bits := wireRange ctx.builder.circuit.nodes.size d.width
    have midInv : DynamicInv inputs states env mid := dynamicInv_addStateNodes inv d.name 0 d.width
    have meaning : BusDenotes inputs states mid bits.size (Bus.ofArray bits) (env bits.size d.name) := by
      have hw : bits.size = d.width := wireRange_size _ _
      refine ⟨rfl,?_,?_⟩
      · exact wireRange_bounded _ _ _ (by simp [mid,addStateNodes])
      · rw [hw,value]
        exact stateWireRange_value ctx d.name d.width inputs states
    have remaining : StatesAgree states env rest
        (stateCount (publishState mid d.name bits).builder.circuit.nodes) := by
      simpa [publishState,mid] using restAgree
    exact ih (publishState mid d.name bits) (dynamicInv_publishState midInv d.name bits meaning) remaining

theorem layoutStateSignals_normInv {types : TypeEnv} {env : InputEnv}
    (signals : List Signal) (ctx : Context) (normal : NormInv types env ctx) :
    NormInv types env (layoutStateSignals signals ctx) := by
  have frame := layoutStateSignals_frame signals ctx
  constructor
  · rw [frame.typeCache]
    exact normal.types
  · intro expr width sign word lookup
    rw [frame.wordCache] at lookup
    rw [frame.words]
    exact normal.memo expr width sign word lookup

theorem layoutStateSignals_sized (types : TypeEnv) (signals : List Signal)
    (signalTypes : ∀ d ∈ signals, d.width = (types d.name).width)
    (ctx : Context) (sized : BindingsSized types ctx) :
    BindingsSized types (layoutStateSignals signals ctx) := by
  induction signals generalizing ctx with
  | nil => exact sized
  | cons d rest ih =>
    apply ih (fun d hd => signalTypes d (List.mem_cons_of_mem _ hd))
    intro name bus lookup
    change (ctx.values.insert d.name
      (Bus.ofArray (wireRange ctx.builder.circuit.nodes.size d.width)))[name]? = some bus at lookup
    by_cases same : d.name = name
    · subst name
      simp only [Std.HashMap.getElem?_insert_self] at lookup
      cases lookup
      simpa [Bus.ofArray] using signalTypes d (by simp)
    · have old : ctx.values[name]? = some bus := by
        simpa only [Std.HashMap.getElem?_insert,beq_iff_eq,same,if_false] using lookup
      exact sized name bus old

theorem allocateStates_dynamicInv (equations : List Equation) {before after : Context}
    (inputs states : Array Bool) (env : InputEnv)
    (inv : DynamicInv inputs states env before)
    (agree : StatesAgree states env (stateSignals before.declarations equations)
      (stateCount before.builder.circuit.nodes))
    (run : allocateStates equations before = .ok ((),after)) :
    DynamicInv inputs states env after := by
  rw [allocateStates_success equations run]
  exact layoutStateSignals_dynamicInv _ _ inputs states env inv agree

theorem allocateStates_normInv (equations : List Equation) {before after : Context}
    {types : TypeEnv} {env : InputEnv} (normal : NormInv types env before)
    (run : allocateStates equations before = .ok ((),after)) : NormInv types env after := by
  rw [allocateStates_success equations run]
  exact layoutStateSignals_normInv _ _ normal

theorem allocateStates_metadata (equations : List Equation) {before after : Context}
    (run : allocateStates equations before = .ok ((),after)) :
    CircuitMetadata before.builder.circuit after.builder.circuit := by
  rw [allocateStates_success equations run]
  exact layoutStateSignals_metadata _ _

theorem allocateStates_prefix (equations : List Equation) {before after : Context}
    (run : allocateStates equations before = .ok ((),after)) : ContextPrefix before after := by
  rw [allocateStates_success equations run]
  exact layoutStateSignals_prefix _ _

theorem allocateStates_sized (equations : List Equation) {before after : Context}
    {types : TypeEnv} (sized : BindingsSized types before)
    (signalTypes : ∀ d ∈ stateSignals before.declarations equations, d.width = (types d.name).width)
    (run : allocateStates equations before = .ok ((),after)) : BindingsSized types after := by
  rw [allocateStates_success equations run]
  exact layoutStateSignals_sized _ _ signalTypes _ sized

theorem countP_no_states (nodes : List Node)
    (noneStates : ∀ node ∈ nodes, isStateNode node = false) :
    nodes.countP isStateNode = 0 := by
  induction nodes with
  | nil => rfl
  | cons node rest ih =>
    simp only [List.countP_cons,noneStates node (by simp),Bool.false_eq_true,
      if_false,ih (fun node member => noneStates node (List.mem_cons_of_mem _ member))]

theorem inputContext_stateCount (design : Design) (options : Synth.Options) :
    stateCount (inputContext design options).builder.circuit.nodes = 0 := by
  obtain ⟨nodes,_,shape,onlyInputs⟩ := inputContext_graph design options
  unfold stateCount
  rw [shape,List.countP_append]
  have noStates : ∀ node ∈ nodes, isStateNode node = false := by
    intro node member
    have hp := onlyInputs node member
    cases node <;> simp_all [isPrimaryInput,isStateNode]
  rw [countP_no_states nodes noStates]
  rfl

theorem initializeDesign_stateCount (design : Design) (options : Synth.Options)
    {initialized : Context}
    (run : initializeDesign (initialContext design options) = .ok ((),initialized)) :
    stateCount initialized.builder.circuit.nodes = 0 := by
  rw [initializeDesign_success run]
  exact inputContext_stateCount design options

theorem stateSignals_member {declarations : Std.HashMap String Signal}
    {equations : List Equation} {signal : Signal}
    (member : signal ∈ stateSignals declarations equations) :
    ∃ equation ∈ equations, equation.clock.isSome = true ∧
      declarations[equation.name]? = some signal := by
  simp only [stateSignals,List.mem_filterMap] at member
  obtain ⟨equation,member,lookup⟩ := member
  split at lookup
  · exact ⟨equation,member,by assumption,lookup⟩
  · contradiction

theorem stateSignals_declared_types {design : Design} {types : TypeEnv} {env : InputEnv}
    (model : DesignSourceModel types env design) :
    ∀ signal ∈ stateSignals (declarationMap design) design.equations.toList,
      signal.width = (types signal.name).width := by
  intro signal member
  obtain ⟨equation,_,_,lookup⟩ := stateSignals_member member
  obtain ⟨declared,_⟩ := declarationMap_lookup design lookup
  exact congrArg WordIR.Ty.width (model.declarations signal declared)

/-- Actual cold input allocation followed by actual state allocation establishes
the resolver invariant from independent original input/current-state slices. -/
theorem allocateStates_after_inputs_dynamicInv (design : Design) (options : Synth.Options)
    (inputs states : Array Bool) (env : InputEnv) {initialized allocated : Context}
    (inputAgree : InputsAgree inputs env design.signals.toList 0)
    (stateAgree : StatesAgree states env
      (stateSignals (declarationMap design) design.equations.toList) 0)
    (initRun : initializeDesign (initialContext design options) = .ok ((),initialized))
    (allocate : allocateStates design.equations.toList initialized = .ok ((),allocated)) :
    DynamicInv inputs states env allocated := by
  apply allocateStates_dynamicInv _ inputs states env
    (initializeDesign_dynamicInv design options inputs states env inputAgree initRun) _ allocate
  rw [initializeDesign_stateCount design options initRun,
    (initializeDesign_frame initRun).source.declarations]
  exact stateAgree

theorem layoutStateSignals_lookup_absent (signals : List Signal) (ctx : Context) (name : String)
    (absent : ∀ d ∈ signals, d.name ≠ name) :
    (layoutStateSignals signals ctx).values[name]? = ctx.values[name]? := by
  induction signals generalizing ctx with
  | nil => rfl
  | cons d rest ih =>
    simp only [layoutStateSignals]
    rw [ih _ (fun d hd => absent d (List.mem_cons_of_mem _ hd))]
    simp [publishState,addStateNodes,Std.HashMap.getElem?_insert,absent d (by simp)]

theorem statePorts_member_name (signals : List Signal) (start : Nat) {port : Port}
    (member : port ∈ statePorts signals start) : port.name ∈ signals.map Signal.name := by
  induction signals generalizing start with
  | nil => simp [statePorts] at member
  | cons d rest ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · simp
    · exact List.mem_cons_of_mem _ (ih _ tail)

/-- Under distinct state names, every structural q bus is the bus stored by
the actual allocator. The list retains exact equation and low-bit order. -/
theorem layoutStateSignals_published (signals : List Signal) (ctx : Context)
    (unique : (signals.map Signal.name).Nodup) :
    ∀ port ∈ statePorts signals ctx.builder.circuit.nodes.size,
      (layoutStateSignals signals ctx).values[port.name]? = some port.bus := by
  induction signals generalizing ctx with
  | nil => simp [statePorts]
  | cons d rest ih =>
    have uniq : d.name ∉ rest.map Signal.name ∧ (rest.map Signal.name).Nodup := by simpa using unique
    intro port member
    rcases List.mem_cons.mp member with rfl | tail
    · change (layoutStateSignals rest
        (publishState (addStateNodes ctx d.name 0 d.width) d.name
          (wireRange ctx.builder.circuit.nodes.size d.width))).values[d.name]? = _
      rw [layoutStateSignals_lookup_absent]
      · simp [publishState]
      · intro later member same
        exact uniq.1 (List.mem_map.mpr ⟨later,member,same⟩)
    · apply ih _ uniq.2 port
      simpa [publishState] using tail

theorem statePorts_signature (signals : List Signal) (start : Nat) :
    (statePorts signals start).map (fun p => (p.name,p.bus.width)) =
      signals.map (fun d => (d.name,d.width)) := by
  induction signals generalizing start with
  | nil => rfl
  | cons d rest ih => simp [statePorts,Bus.ofArray,ih]

/-- Flattening all allocated q buses gives precisely the contiguous state
region, with no omitted or reordered bit. -/
theorem statePorts_bits (signals : List Signal) (start : Nat) :
    (statePorts signals start).flatMap (fun p => p.bus.bits.toList) =
      (wireRange start (stateBitCount signals)).toList := by
  induction signals generalizing start with
  | nil => simp [statePorts,stateBitCount,wireRange]
  | cons d rest ih =>
    simp [statePorts,ih,bits_ofArray,wireRange,stateBitCount]

theorem allocateStates_published (equations : List Equation) {before after : Context}
    (unique : ((stateSignals before.declarations equations).map Signal.name).Nodup)
    (run : allocateStates equations before = .ok ((),after)) :
    ∀ port ∈ statePorts (stateSignals before.declarations equations) before.builder.circuit.nodes.size,
      after.values[port.name]? = some port.bus := by
  rw [allocateStates_success equations run]
  exact layoutStateSignals_published _ _ unique

end LeanEDA.StateInitialization
