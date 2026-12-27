import LeanEDA.ContextualResolverProofs

/-!
# Actual cold synthesis maps

The executable map folds retain their existing last-declaration/equation-wins
behavior. These lemmas expose membership and key provenance, and completeness
when names are unique. They do not add validation or reject duplicate entries.
The design-level source model talks about original array members, rather than
assuming facts about manually constructed hash maps.
-/
namespace LeanEDA.InitializationMaps
open Synth Elab Backend SourceSizing WordDagSemantics
open DagProofs LoweringCacheProofs ContextExtensionProofs
open ContextualNormalizeProofs ContextualResolverProofs

/-- The list presentation of the executable left-to-right insertion fold. -/
def foldNamed (key : α → String) (items : List α)
    (initial : Std.HashMap String α) : Std.HashMap String α :=
  items.foldl (fun m item => m.insert (key item) item) initial

/-- A successful lookup either came from the initial map, or from an actual
source item inserted under its own key. No uniqueness assumption is needed. -/
theorem foldNamed_lookup (key : α → String) (items : List α)
    (initial : Std.HashMap String α) {name : String} {value : α}
    (h : (foldNamed key items initial)[name]? = some value) :
    initial[name]? = some value ∨ (value ∈ items ∧ key value = name) := by
  induction items generalizing initial with
  | nil => exact Or.inl h
  | cons item rest ih =>
    change (foldNamed key rest (initial.insert (key item) item))[name]? = some value at h
    rcases ih _ h with h | ⟨hmem, hkey⟩
    · rw [Std.HashMap.getElem?_insert] at h
      split at h
      · have same : item = value := Option.some.inj h
        subst value
        exact Or.inr ⟨by simp, by simpa using ‹(key item == name) = true›⟩
      · exact Or.inl h
    · exact Or.inr ⟨List.mem_cons_of_mem _ hmem, hkey⟩

/-- Folding items with different keys leaves this lookup unchanged. -/
theorem foldNamed_lookup_absent (key : α → String) (items : List α)
    (initial : Std.HashMap String α) (name : String)
    (absent : ∀ value ∈ items, key value ≠ name) :
    (foldNamed key items initial)[name]? = initial[name]? := by
  induction items generalizing initial with
  | nil => rfl
  | cons item rest ih =>
    change (foldNamed key rest (initial.insert (key item) item))[name]? = initial[name]?
    rw [ih _ (fun value hmem => absent value (List.mem_cons_of_mem _ hmem))]
    simp [Std.HashMap.getElem?_insert, absent item (by simp)]

/-- Every item with a unique name survives the actual insertion fold. -/
theorem foldNamed_lookup_member (key : α → String) (items : List α)
    (initial : Std.HashMap String α) (unique : (items.map key).Nodup)
    {value : α} (member : value ∈ items) :
    (foldNamed key items initial)[key value]? = some value := by
  induction items generalizing initial with
  | nil => simp at member
  | cons item rest ih =>
    have unique' : key item ∉ rest.map key ∧ (rest.map key).Nodup := by simpa using unique
    rcases List.mem_cons.mp member with rfl | member
    · change (foldNamed key rest (initial.insert (key value) value))[key value]? = some value
      rw [foldNamed_lookup_absent]
      · simp
      · intro later hlater heq
        exact unique'.1 (List.mem_map.mpr ⟨later, hlater, heq⟩)
    · exact ih _ unique'.2 member

/-- The final inserted entry wins, including when earlier entries use its name. -/
theorem foldNamed_lookup_last (key : α → String) (items : List α)
    (initial : Std.HashMap String α) (value : α) :
    (foldNamed key (items ++ [value]) initial)[key value]? = some value := by
  simp [foldNamed, List.foldl_append]

@[simp] theorem declarationMap_eq_foldNamed (design : Design) :
    declarationMap design = foldNamed Signal.name design.signals.toList {} := by
  simp [declarationMap, foldNamed, Array.foldl_toList]

@[simp] theorem equationMap_eq_foldNamed (design : Design) :
    equationMap design = foldNamed Equation.name design.equations.toList {} := by
  simp [equationMap, foldNamed, Array.foldl_toList]

/-- Every actual declaration lookup comes from the original signal array. -/
theorem declarationMap_lookup (design : Design) {name : String} {declaration : Signal}
    (h : (declarationMap design)[name]? = some declaration) :
    declaration ∈ design.signals ∧ declaration.name = name := by
  rw [declarationMap_eq_foldNamed] at h
  rcases foldNamed_lookup Signal.name design.signals.toList {} h with h | h
  · simp at h
  · simpa using h

/-- Every actual equation lookup comes from the original equation array. -/
theorem equationMap_lookup (design : Design) {name : String} {equation : Equation}
    (h : (equationMap design)[name]? = some equation) :
    equation ∈ design.equations ∧ equation.name = name := by
  rw [equationMap_eq_foldNamed] at h
  rcases foldNamed_lookup Equation.name design.equations.toList {} h with h | h
  · simp at h
  · simpa using h

theorem declarationMap_lookup_member (design : Design)
    (unique : (design.signals.toList.map Signal.name).Nodup)
    {declaration : Signal} (member : declaration ∈ design.signals) :
    (declarationMap design)[declaration.name]? = some declaration := by
  rw [declarationMap_eq_foldNamed]
  exact foldNamed_lookup_member _ _ _ unique (by simpa using member)

theorem equationMap_lookup_member (design : Design)
    (unique : (design.equations.toList.map Equation.name).Nodup)
    {equation : Equation} (member : equation ∈ design.equations) :
    (equationMap design)[equation.name]? = some equation := by
  rw [equationMap_eq_foldNamed]
  exact foldNamed_lookup_member _ _ _ unique (by simpa using member)

theorem declarationMap_lookup_none (design : Design) (name : String)
    (absent : ∀ declaration ∈ design.signals, declaration.name ≠ name) :
    (declarationMap design)[name]? = none := by
  rw [declarationMap_eq_foldNamed, foldNamed_lookup_absent]
  · simp
  · intro declaration member
    exact absent declaration (by simpa using member)

theorem equationMap_lookup_none (design : Design) (name : String)
    (absent : ∀ equation ∈ design.equations, equation.name ≠ name) :
    (equationMap design)[name]? = none := by
  rw [equationMap_eq_foldNamed, foldNamed_lookup_absent]
  · simp
  · intro equation member
    exact absent equation (by simpa using member)

@[simp] theorem initialContext_design (design : Design) (options : Synth.Options) :
    (initialContext design options).design = design := rfl
@[simp] theorem initialContext_options (design : Design) (options : Synth.Options) :
    (initialContext design options).options = options := rfl
@[simp] theorem initialContext_declarations (design : Design) (options : Synth.Options) :
    (initialContext design options).declarations = declarationMap design := rfl
@[simp] theorem initialContext_equations (design : Design) (options : Synth.Options) :
    (initialContext design options).equations = equationMap design := rfl
@[simp] theorem initialContext_builder (design : Design) (options : Synth.Options) :
    (initialContext design options).builder = {} := rfl
@[simp] theorem initialContext_values (design : Design) (options : Synth.Options) :
    (initialContext design options).values = {} := rfl
@[simp] theorem initialContext_words (design : Design) (options : Synth.Options) :
    (initialContext design options).words = #[] := rfl
@[simp] theorem initialContext_lowered (design : Design) (options : Synth.Options) :
    (initialContext design options).lowered = {} := rfl
@[simp] theorem initialContext_typeCache (design : Design) (options : Synth.Options) :
    (initialContext design options).typeCache = {} := rfl
@[simp] theorem initialContext_wordCache (design : Design) (options : Synth.Options) :
    (initialContext design options).wordCache = {} := rfl
@[simp] theorem initialContext_visiting (design : Design) (options : Synth.Options) :
    (initialContext design options).visiting = {} := rfl

/-- The actual cold builder is the established two-constant good builder. -/
theorem initialContext_good (design : Design) (options : Synth.Options) :
    Good (initialContext design options).builder := good_empty

/-- Production initialization starts with genuinely empty normalization caches. -/
theorem initialContext_normInv (design : Design) (options : Synth.Options)
    (types : TypeEnv) (env : InputEnv) : NormInv types env (initialContext design options) :=
  NormInv.empty types env _ rfl rfl

/-- Before allocating inputs, the empty name bindings satisfy the invariant
for any independent environment. Input correspondence is a separate next step. -/
theorem initialContext_dynamicInv (design : Design) (options : Synth.Options)
    (inputs states : Array Bool) (env : InputEnv) :
    DynamicInv inputs states env (initialContext design options) := by
  refine ⟨WordDagSemantics.Topological.empty,
    CacheGood.empty inputs states env _ _ (initialContext_good design options) rfl, ?_⟩
  intro name bus h
  simp at h

/-- Source obligations stated on the original design arrays. If names repeat,
this condition checks every matching source member; executable maps still use
last-wins insertion. No unique-name or duplicate-validation claim is hidden. -/
structure DesignSourceModel (types : TypeEnv) (env : InputEnv) (design : Design) : Prop where
  declarations : ∀ declaration ∈ design.signals,
    (⟨declaration.width, declaration.signed⟩ : WordIR.Ty) = types declaration.name
  equations : ∀ declaration ∈ design.signals, ∀ equation ∈ design.equations,
    declaration.name = equation.name → equation.clock.isSome = false →
    ∃ expr : SourceExpr, equation.rhs = expr.rtl ∧
      expr.assign types env declaration.width = env declaration.width declaration.name

/-- Membership-based source facts establish the exact resolver model for any
context carrying the production map folds, including after input allocation. -/
theorem DesignSourceModel.toSizedDesign_of_maps
    {types : TypeEnv} {env : InputEnv} {design : Design}
    (model : DesignSourceModel types env design) {ctx : Context}
    (declarations : ctx.declarations = declarationMap design)
    (equations : ctx.equations = equationMap design) :
    SizedDesign types env ctx := by
  constructor
  · intro name declaration h
    rw [declarations] at h
    obtain ⟨member, hname⟩ := declarationMap_lookup design h
    simpa only [hname] using model.declarations declaration member
  · intro name declaration equation hd he hc
    rw [declarations] at hd
    rw [equations] at he
    obtain ⟨hdecl, hdeclname⟩ := declarationMap_lookup design hd
    obtain ⟨heq, heqname⟩ := equationMap_lookup design he
    obtain ⟨expr, hrhs, hvalue⟩ := model.equations declaration hdecl equation heq
      (hdeclname.trans heqname.symm) hc
    exact ⟨expr, hrhs, by simpa only [hdeclname] using hvalue⟩

theorem DesignSourceModel.toSizedDesign
    {types : TypeEnv} {env : InputEnv} {design : Design}
    (model : DesignSourceModel types env design) (options : Synth.Options) :
    SizedDesign types env (initialContext design options) :=
  model.toSizedDesign_of_maps rfl rfl

end LeanEDA.InitializationMaps
