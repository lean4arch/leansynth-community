import LeanEDA.InputInitialization
import LeanEDA.InputEvaluation

/-! Original positional input slices establish the real initializer's resolver
invariants. Source environments are parameters with explicit input agreement. -/
namespace LeanEDA.InputInitialization
open Backend Synth Elab DagProofs BackendWordProofs BackendBusProofs
open LoweringCacheProofs LoweringProofs ContextExtensionProofs DynamicLoweringProofs
open SourceSizing ContextualNormalizeProofs InputEvaluation InitializationMaps

/-- A constant prefix followed only by a known number of primary-input nodes. -/
def InputGraph (ctx : Context) (count : Nat) : Prop :=
  ∃ nodes : List Node, nodes.length = count ∧
    ctx.builder.circuit.nodes.toList = [.const false,.const true] ++ nodes ∧
    ∀ node ∈ nodes, isPrimaryInput node = true

theorem InputGraph.size {ctx : Context} {count : Nat} (h : InputGraph ctx count) :
    ctx.builder.circuit.nodes.size = 2+count := by
  obtain ⟨nodes,hn,hs,_⟩ := h
  have hl := congrArg List.length hs
  simp [hn] at hl
  omega

theorem InputGraph.value {ctx : Context} {count : Nat} (h : InputGraph ctx count)
    (inputs states : Array Bool) (i : Nat) (hi : i < count) :
    contextValues inputs states ctx (2+i) = inputs[i]?.getD false := by
  obtain ⟨nodes,hn,hs,ho⟩ := h
  exact evaluate_inputOnly_tail ctx.builder.circuit nodes hs ho inputs states i (by omega)

theorem inputGraph_initial (design : Design) (options : Synth.Options) :
    InputGraph (initialContext design options) 0 :=
  ⟨[],rfl,rfl,by simp⟩

theorem InputGraph.addInputNodes {ctx : Context} {count : Nat} (h : InputGraph ctx count)
    (name : String) (first width : Nat) :
    InputGraph (addInputNodes ctx name first width) (count+width) := by
  obtain ⟨nodes,hn,hs,ho⟩ := h
  refine ⟨nodes ++ ((List.range' first width).map (Node.input name)),?_,?_,?_⟩
  · simp [hn]
  · change (ctx.builder.circuit.nodes ++ inputNodes name first width).toList = _
    rw [Array.toList_append, hs]
    simp [inputNodes, List.append_assoc]
  · intro node member
    rcases List.mem_append.mp member with old | new
    · exact ho node old
    · obtain ⟨bit,_,rfl⟩ := List.mem_map.mp new
      rfl

theorem InputGraph.publishInput {ctx : Context} {count : Nat} (h : InputGraph ctx count)
    (name : String) (bits : Array Wire) : InputGraph (publishInput ctx name bits) count := h

theorem layoutInputs_graph (signals : List Signal) (ctx : Context) (count : Nat)
    (h : InputGraph ctx count) :
    InputGraph (layoutInputs signals ctx) (count+inputBitCount signals) := by
  induction signals generalizing ctx count with
  | nil => simpa [layoutInputs, inputBitCount] using h
  | cons d rest ih =>
    by_cases hd : d.dir == some .input
    · simpa [layoutInputs, inputBitCount, hd, Nat.add_assoc] using
        ih _ (count+d.width) ((h.addInputNodes d.name 0 d.width).publishInput d.name
          (wireRange ctx.builder.circuit.nodes.size d.width))
    · simpa [layoutInputs, inputBitCount, hd] using ih ctx count h

theorem inputContext_graph (design : Design) (options : Synth.Options) :
    InputGraph (inputContext design options) (inputBitCount design.signals.toList) := by
  have h : InputGraph (namedContext (initialContext design options)) 0 :=
    inputGraph_initial design options
  simpa only [Nat.zero_add] using layoutInputs_graph design.signals.toList _ 0 h

theorem inputSlice_eq_bitsValue (inputs : Array Bool) (offset width : Nat) :
    inputSlice inputs offset width =
      BitVec.ofNat width (bitsValue ((List.range width).map
        (fun i => inputs[offset+i]?.getD false))) := by
  apply BitVec.eq_of_toNat_eq
  simp only [inputSlice, BitVec.toNat_setWidth, ofBoolListLE_toNat, BitVec.toNat_ofNat]

theorem wireRange_bounded (start width limit : Nat) (bound : start+width ≤ limit) :
    Bounded limit (wireRange start width).toList := by
  intro wire hw
  have rangeBound : start ≤ wire ∧ wire < start+width := by simpa [wireRange] using hw
  exact Nat.lt_of_lt_of_le rangeBound.2 bound

/-- A contiguous sub-bus in the initialized input graph denotes its original
positional input slice, including zero-width slices and short input arrays. -/
theorem wireRange_value {ctx : Context} {count : Nat} (graph : InputGraph ctx count)
    (inputs states : Array Bool) (offset width : Nat) (bound : offset+width ≤ count) :
    busWord width (Bus.ofArray (wireRange (2+offset) width))
      (contextValues inputs states ctx) = inputSlice inputs offset width := by
  rw [inputSlice_eq_bitsValue]
  unfold busWord
  congr 1
  simp only [bits_ofArray, wireRange, List.toList_toArray, List.range'_eq_map_range, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi : i < width := List.mem_range.mp hi
  simpa [Function.comp_def, Nat.add_assoc] using graph.value inputs states (offset+i) (by omega)

theorem addInputNodes_prefix (ctx : Context) (name : String) (first count : Nat) :
    ContextPrefix ctx (addInputNodes ctx name first count) := by
  refine ⟨⟨by simp [addInputNodes],?_⟩,WordPrefix.refl _⟩
  intro i hi
  exact Array.getElem?_append_left hi

theorem dynamicInv_addInputNodes {inputs states : Array Bool} {env : InputEnv} {ctx : Context}
    (inv : DynamicInv inputs states env ctx) (name : String) (first count : Nat) :
    DynamicInv inputs states env (addInputNodes ctx name first count) :=
  inv.extend (addInputNodes_prefix ctx name first count) inv.topological
    (addInputNodes_good ctx name first count inv.cache.builder) rfl rfl

theorem dynamicInv_publishInput {inputs states : Array Bool} {env : InputEnv} {ctx : Context}
    (inv : DynamicInv inputs states env ctx) (name : String) (bits : Array Wire)
    (meaning : BusDenotes inputs states ctx bits.size (Bus.ofArray bits) (env bits.size name)) :
    DynamicInv inputs states env (publishInput ctx name bits) := by
  have hp : ContextPrefix ctx (publishInput ctx name bits) := ⟨Prefix.refl _,WordPrefix.refl _⟩
  have good : Good (publishInput ctx name bits).builder :=
    ⟨inv.cache.builder.zero,inv.cache.builder.one,inv.cache.builder.topological,inv.cache.builder.sharing⟩
  refine ⟨inv.topological,inv.cache.of_prefix hp good rfl,?_⟩
  intro key bus lookup
  change (ctx.values.insert name (Bus.ofArray bits))[key]? = some bus at lookup
  by_cases same : name = key
  · subst key
    simp only [Std.HashMap.getElem?_insert_self] at lookup
    cases lookup
    exact meaning.of_prefix hp
  · have old : ctx.values[key]? = some bus := by
      simpa only [Std.HashMap.getElem?_insert, beq_iff_eq, same, if_false] using lookup
    exact (inv.bindings key bus old).of_prefix hp

/-- Original input-array values associated with source input declarations.
Repeated names are permitted only when the supplied environment satisfies every
corresponding input obligation; no duplicate validation is assumed. -/
def InputsAgree (inputs : Array Bool) (env : InputEnv) : List Signal → Nat → Prop
  | [], _ => True
  | d :: rest, offset =>
    if d.dir == some .input then
      env d.width d.name = inputSlice inputs offset d.width ∧
        InputsAgree inputs env rest (offset+d.width)
    else InputsAgree inputs env rest offset

theorem layoutInputs_dynamicInv (signals : List Signal) (ctx : Context) (offset : Nat)
    (inputs states : Array Bool) (env : InputEnv)
    (graph : InputGraph ctx offset) (inv : DynamicInv inputs states env ctx)
    (agree : InputsAgree inputs env signals offset) :
    DynamicInv inputs states env (layoutInputs signals ctx) := by
  induction signals generalizing ctx offset with
  | nil => exact inv
  | cons d rest ih =>
    by_cases hd : d.dir == some .input
    · obtain ⟨value,restAgree⟩ : env d.width d.name = inputSlice inputs offset d.width ∧
          InputsAgree inputs env rest (offset+d.width) := by simpa [InputsAgree, hd] using agree
      let mid := addInputNodes ctx d.name 0 d.width
      let bits := wireRange ctx.builder.circuit.nodes.size d.width
      have midGraph : InputGraph mid (offset+d.width) := graph.addInputNodes d.name 0 d.width
      have midInv : DynamicInv inputs states env mid := dynamicInv_addInputNodes inv d.name 0 d.width
      have meaning : BusDenotes inputs states mid bits.size (Bus.ofArray bits) (env bits.size d.name) := by
        have hw : bits.size = d.width := wireRange_size _ _
        refine ⟨rfl,?_,?_⟩
        · exact wireRange_bounded _ _ _ (by simp [mid, addInputNodes])
        · rw [hw, value]
          change busWord d.width (Bus.ofArray (wireRange ctx.builder.circuit.nodes.size d.width))
            (contextValues inputs states mid) = _
          rw [graph.size]
          exact wireRange_value midGraph inputs states offset d.width (by omega)
      have result := ih (publishInput mid d.name bits) (offset+d.width)
        (midGraph.publishInput d.name bits) (dynamicInv_publishInput midInv d.name bits meaning) restAgree
      simpa [layoutInputs, hd, mid, bits] using result
    · simpa [layoutInputs, hd] using ih ctx offset graph inv (by simpa [InputsAgree, hd] using agree)

/-- The actual cold initializer establishes every graph/cache/name-binding
premise of the resolver using only source input agreement. -/
theorem inputContext_dynamicInv (design : Design) (options : Synth.Options)
    (inputs states : Array Bool) (env : InputEnv)
    (agree : InputsAgree inputs env design.signals.toList 0) :
    DynamicInv inputs states env (inputContext design options) := by
  have inv := initialContext_dynamicInv design options inputs states env
  have namedInv : DynamicInv inputs states env (namedContext (initialContext design options)) := by
    refine ⟨inv.topological,?_,?_⟩
    · exact CacheGood.empty _ _ _ _ _ ⟨good_empty.zero,good_empty.one,good_empty.topological,good_empty.sharing⟩ rfl
    · intro name bus lookup
      simp [namedContext, initialContext] at lookup
  exact layoutInputs_dynamicInv _ _ 0 inputs states env
    (inputGraph_initial design options) namedInv agree

theorem initializeDesign_dynamicInv (design : Design) (options : Synth.Options)
    (inputs states : Array Bool) (env : InputEnv)
    (agree : InputsAgree inputs env design.signals.toList 0) {after : Context}
    (run : initializeDesign (initialContext design options) = .ok ((),after)) :
    DynamicInv inputs states env after := by
  have exactLayout := initializeDesign_success run
  rw [exactLayout]
  exact inputContext_dynamicInv design options inputs states env agree

/-- Array-range spelling used by the retained concrete demos. -/
theorem wireRange_eq_arrayRange (start width : Nat) :
    wireRange start width = (Array.range width).map (fun i => start+i) := by
  apply Array.toList_inj.mp
  simp [wireRange, List.range'_eq_map_range]

theorem inputArrayRange_value {ctx : Context} {count : Nat} (graph : InputGraph ctx count)
    (inputs states : Array Bool) (offset width : Nat) (bound : offset+width ≤ count) :
    busWord width (Bus.ofArray ((Array.range width).map (fun i => 2+offset+i)))
      (contextValues inputs states ctx) = inputSlice inputs offset width := by
  rw [← wireRange_eq_arrayRange]
  exact wireRange_value graph inputs states offset width bound

end LeanEDA.InputInitialization
