import Lean
import Std.Data.HashMap.Lemmas

/-!
First-match indexes for the Lean RTL elaborator. The right-to-left insertion
order deliberately preserves `Array.find?` even when the input has duplicate
keys. The certificate is tied to the actual array, so a scope cannot retain an
index for a different declaration table.
-/
namespace LeanEDA.NameIndexV62

def table (entries : Array α) (key : α → String) : Std.HashMap String α :=
  entries.foldr (fun value index => index.insert (key value) value) {}

private theorem fold_lookup (entries : List α) (key : α → String)
    (initial : Std.HashMap String α) (name : String) :
    (entries.foldr (fun value index => index.insert (key value) value) initial)[name]? =
      (entries.find? (fun value => key value == name)).or initial[name]? := by
  induction entries with
  | nil => simp
  | cons value rest ih =>
    cases h : key value == name <;>
      simp [List.foldr_cons, Std.HashMap.getElem?_insert, List.find?_cons, ih, h]

theorem table_lookup (entries : Array α) (key : α → String) (name : String) :
    (table entries key)[name]? = entries.find? (fun value => key value == name) := by
  cases entries with
  | mk entries =>
    simpa [table] using fold_lookup entries key ({} : Std.HashMap String α) name

private theorem list_find_isSome_eq_any (entries : List α) (predicate : α → Bool) :
    (entries.find? predicate).isSome = entries.any predicate := by
  induction entries with
  | nil => simp
  | cons value rest ih =>
    cases h : predicate value <;> simp [List.find?_cons, h, ih]

theorem find_isSome_eq_any (entries : Array α) (predicate : α → Bool) :
    (entries.find? predicate).isSome = entries.any predicate := by
  simpa using list_find_isSome_eq_any entries.toList predicate

theorem find_push (entries : Array α) (predicate : α → Bool) (value : α) :
    ((entries.push value).find? predicate) =
      (entries.find? predicate).or (if predicate value then some value else none) := by
  cases entries with
  | mk entries =>
    cases h : predicate value <;> simp [List.find?_append, List.find?_cons, h]

structure Index (entries : Array α) (key : α → String) where
  data : Std.HashMap String α
  correct : ∀ name, data[name]? = entries.find? (fun value => key value == name)

def build (entries : Array α) (key : α → String) : Index entries key :=
  ⟨table entries key,table_lookup entries key⟩

def Index.find {α : Type u} {entries : Array α} {key : α → String}
    (index : Index entries key) (name : String) : Option α :=
  index.data[name]?

@[simp] theorem Index.find_eq {α : Type u} {entries : Array α} {key : α → String}
    (index : Index entries key) (name : String) :
    index.find name = entries.find? (fun value => key value == name) := index.correct name

/-- Incremental append preserves the original first hit without rescanning. -/
def Index.push {α : Type u} {entries : Array α} {key : α → String}
    (index : Index entries key) (value : α) : Index (entries.push value) key where
  data := if index.data[key value]?.isSome then index.data
    else index.data.insert (key value) value
  correct := by
    intro name
    rw [find_push]
    by_cases same : key value = name
    · subst name
      rw [← index.correct]
      cases h : index.data[key value]? <;>
        simp [h, Std.HashMap.getElem?_insert]
    · rw [← index.correct]
      have hfalse : (key value == name) = false := beq_eq_false_iff_ne.mpr same
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Option.or_none]
      split <;> simp [Std.HashMap.getElem?_insert, hfalse]

instance {α : Type u} {entries : Array α} {key : α → String} :
    Inhabited (Index entries key) := ⟨build entries key⟩

/-- The previous procedural binding-table interface. Only lookup is observed. -/
def bindingLookup (entries : List (String × α)) (name : String) : Option α :=
  (entries.find? (fun entry => entry.1 == name)).map Prod.snd

def bindingPut (entries : List (String × α)) (name : String) (value : α) : List (String × α) :=
  (entries.filter (fun entry => entry.1 != name)) ++ [(name,value)]

theorem bindingPut_lookup (entries : List (String × α)) (name query : String) (value : α) :
    bindingLookup (bindingPut entries name value) query =
      if name == query then some value else bindingLookup entries query := by
  induction entries with
  | nil => cases h : name == query <;> simp [bindingPut,bindingLookup,List.find?_cons,h]
  | cons entry rest ih =>
    rcases entry with ⟨key,old⟩
    by_cases hk : key = name <;> by_cases hq : name = query <;>
      by_cases hkey : key = query <;>
      simp_all [bindingPut,bindingLookup,List.filter_cons,List.find?_cons]

/-- Production update used by procedural elaboration. -/
def replace (index : Std.HashMap String α) (name : String) (value : α) : Std.HashMap String α :=
  index.insert name value

theorem replace_reference_eq (index : Std.HashMap String α)
    (entries : List (String × α))
    (agree : ∀ name, index[name]? = bindingLookup entries name)
    (name query : String) (value : α) :
    (replace index name value)[query]? = bindingLookup (bindingPut entries name value) query := by
  rw [replace,Std.HashMap.getElem?_insert,bindingPut_lookup,agree]

end LeanEDA.NameIndexV62
