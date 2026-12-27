import LeanEDA.Lut6
import LeanEDA.BackendBusProofs

/-! Truth-table indexing and a checked local-cone table interpreter. The
invariant relates each cached truth table to every source-gate realization;
there is no bound on the number of original primary inputs or state bits. -/
namespace LeanEDA.Lut6Tables
open Backend DagProofs Lut6 BackendBusProofs

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

abbrev Tables := Std.HashMap Wire (BitVec 64)

def address (pins : List Wire) (values : Wire → Bool) : Nat :=
  LeanEDA.bitsValue (pins.map values)

theorem address_bound (pins : List Wire) (width : pins.length ≤ 6) (values : Wire → Bool) :
    address pins values < 64 := by
  have small := WordRefinement.bitsValue_lt (pins.map values)
  have powers : 2^pins.length ≤ 2^6 := Nat.pow_le_pow_right (by decide) width
  simp only [List.length_map] at small
  exact Nat.lt_of_lt_of_le small powers

theorem variableTable_bit (slot row : Nat) (bound : row < 64) :
    (variableTable slot).getLsbD row = row.testBit slot := by
  simp only [variableTable,BitVec.getLsbD_setWidth,BitVec.getLsb_ofBoolListLE,
    List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range bound,
    bound,decide_true,Bool.true_and]
  rfl

theorem variableTable_address (pins : List Wire) (width : pins.length ≤ 6)
    (values : Wire → Bool) (slot wire : Nat) (lookup : pins[slot]? = some wire) :
    (variableTable slot).getLsbD (address pins values) = values wire := by
  rw [variableTable_bit _ _ (address_bound pins width values)]
  simp only [address,bitsValue_testBit,List.getD_eq_getElem?_getD,List.getElem?_map,
    lookup,Option.map_some,Option.getD_some]
  rfl

theorem constantTable_bit (value : Bool) (row : Nat) (bound : row < 64) :
    (constantTable value).getLsbD row = value := by
  cases value with
  | false => simp [constantTable]
  | true =>
    change (BitVec.allOnes 64).getLsbD row = true
    simp only [BitVec.getLsbD_allOnes,bound,decide_true]

theorem nandTable_bit (left right : BitVec 64) (row : Nat) (bound : row < 64) :
    (~~~(left &&& right)).getLsbD row = !(left.getLsbD row && right.getLsbD row) := by
  simp [BitVec.getLsbD_not,BitVec.getLsbD_and,bound]

def TableCorrect (nodes : Array Node) (pins : List Wire) (wire : Wire)
    (table : BitVec 64) : Prop :=
  ∀ values, Realizes nodes values → table.getLsbD (address pins values) = values wire

def CacheCorrect (nodes : Array Node) (pins : List Wire) (tables : Tables) : Prop :=
  ∀ wire table, tables[wire]? = some table → TableCorrect nodes pins wire table

theorem cache_empty (nodes : Array Node) (pins : List Wire) :
    CacheCorrect nodes pins ({} : Tables) := by
  intro wire table lookup
  simp at lookup

theorem cache_insert {nodes : Array Node} {pins : List Wire} {tables : Tables}
    (correct : CacheCorrect nodes pins tables) (wire : Wire) (table : BitVec 64)
    (value : TableCorrect nodes pins wire table) :
    CacheCorrect nodes pins (tables.insert wire table) := by
  intro other result lookup
  rw [Std.HashMap.getElem?_insert] at lookup
  split at lookup
  · next same =>
    have same : wire = other := eq_of_beq same
    subst other
    cases lookup
    exact value
  · exact correct other result lookup

/-- Stop at a cut pin, otherwise read the actual source node. NAND operands
must already have checked tables. An unbound primary/state leaf is refused. -/
def tableAt (nodes : Array Node) (pins : List Wire) (tables : Tables)
    (wire : Wire) : Option (BitVec 64) :=
  match pins.idxOf? wire with
  | some slot => some (variableTable slot)
  | none =>
    match nodes[wire]? with
    | some (.const value) => some (constantTable value)
    | some (.nand left right) =>
      match tables[left]?,tables[right]? with
      | some a,some b => some (~~~(a &&& b))
      | _,_ => none
    | _ => none

theorem tableAt_correct (nodes : Array Node) (pins : List Wire) (width : pins.length ≤ 6)
    (tables : Tables) (correct : CacheCorrect nodes pins tables)
    (wire : Wire) (table : BitVec 64) (run : tableAt nodes pins tables wire = some table) :
    TableCorrect nodes pins wire table := by
  unfold tableAt at run
  cases boundary : pins.idxOf? wire with
  | some slot =>
    simp only [boundary,Option.some.injEq] at run
    subst table
    have found := List.of_findIdx?_eq_some (show pins.findIdx? (· == wire) = some slot from boundary)
    have lookup : pins[slot]? = some wire := by
      cases entry : pins[slot]? with
      | none => simp [entry] at found
      | some value =>
        have equal : value = wire := by simpa [entry] using found
        cases equal
        rfl
    exact fun values _ => variableTable_address pins width values slot wire lookup
  | none =>
    simp only [boundary] at run
    cases source : nodes[wire]? with
    | none => simp [source] at run
    | some node =>
      cases node with
      | input name bit => simp [source] at run
      | state name bit => simp [source] at run
      | const value =>
        simp only [source,Option.some.injEq] at run
        subst table
        intro values realizes
        exact (constantTable_bit value _ (address_bound pins width values)).trans
          (realizes wire (.const value) source).symm
      | nand left right =>
        simp only [source] at run
        cases a : tables[left]? with
        | none => simp [a] at run
        | some leftTable =>
          cases b : tables[right]? with
          | none => simp [a,b] at run
          | some rightTable =>
            simp only [a,b,Option.some.injEq] at run
            subst table
            intro values realizes
            rw [nandTable_bit _ _ _ (address_bound pins width values),
              correct left leftTable a values realizes,correct right rightTable b values realizes]
            exact (realizes wire (.nand left right) source).symm

/-- A trace is only a proposed topological order; each table is recomputed by
the checker, never accepted from an untrusted claimed intermediate value. -/
def computeTrace (nodes : Array Node) (pins : List Wire) :
    List Wire → Tables → Option Tables
  | [], tables => some tables
  | wire :: rest, tables =>
    match tableAt nodes pins tables wire with
    | none => none
    | some table => computeTrace nodes pins rest (tables.insert wire table)

theorem computeTrace_correct (nodes : Array Node) (pins : List Wire)
    (width : pins.length ≤ 6) (trace : List Wire) (before after : Tables)
    (correct : CacheCorrect nodes pins before)
    (run : computeTrace nodes pins trace before = some after) :
    CacheCorrect nodes pins after := by
  induction trace generalizing before with
  | nil => cases run; exact correct
  | cons wire rest ih =>
    simp only [computeTrace] at run
    cases next : tableAt nodes pins before wire with
    | none => simp [next] at run
    | some table =>
      simp only [next] at run
      exact ih _ (cache_insert correct wire table
        (tableAt_correct nodes pins width before correct wire table next)) run

structure CertifiedTable (nodes : Array Node) (pins : List Wire)
    (wire : Wire) (table : BitVec 64) where
  width : pins.length ≤ 6
  trace : List Wire
  cache : Tables
  checked : computeTrace nodes pins trace {} = some cache
  root : cache[wire]? = some table

theorem CertifiedTable.correct {nodes : Array Node} {pins : List Wire}
    {wire : Wire} {table : BitVec 64} (cert : CertifiedTable nodes pins wire table) :
    TableCorrect nodes pins wire table :=
  computeTrace_correct nodes pins cert.width cert.trace {} cert.cache (cache_empty nodes pins)
    cert.checked wire table cert.root

end LeanEDA.Lut6Tables
