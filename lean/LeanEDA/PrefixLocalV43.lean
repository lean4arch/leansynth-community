import LeanEDA.RewriteCertificate
import LeanEDA.Lut6Certificate

/-!
Local Boolean admission for arithmetic recovery.  The matcher and prefix
scheduler are untrusted.  Each accepted local identity is independently
interpreted over every valuation of its at-most-six cut pins, using the
existing kernel-proved NAND-cone interpreter.
-/
namespace LeanEDA.PrefixLocalV43
open Backend DagProofs Lut6Tables

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

structure ExpressionTable (pins : List Wire) (expr : LeanEDA.Expr) where
  table : BitVec 64
  correct : ∀ values, table.getLsbD (address pins values) = expr.eval values

def expressionTable (pins : List Wire) (width : pins.length ≤ 6) :
    (expr : LeanEDA.Expr) → Except String (ExpressionTable pins expr)
  | .var wire =>
    match lookup : pins.idxOf? wire with
    | none => .error "prefix certificate: expression uses a wire outside its cut"
    | some index => .ok ⟨Lut6.variableTable index,by
        intro values
        have found := List.of_findIdx?_eq_some
          (show pins.findIdx? (· == wire) = some index from lookup)
        have atPin : pins[index]? = some wire := by
          cases entry : pins[index]? with
          | none => simp [entry] at found
          | some actual =>
            have same : actual = wire := by simpa [entry] using found
            cases same
            rfl
        exact variableTable_address pins width values index wire atPin⟩
  | .zero => .ok ⟨0,by intro values; simp [LeanEDA.Expr.eval]⟩
  | .one => .ok ⟨-1,by
      intro values
      exact constantTable_bit true _ (address_bound pins width values)⟩
  | .neg a => do
    let a' ← expressionTable pins width a
    return ⟨~~~a'.table,by
      intro values
      simp only [BitVec.getLsbD_not,address_bound pins width values,decide_true,
        Bool.true_and,a'.correct,LeanEDA.Expr.eval]⟩
  | .conj a b => do
    let a' ← expressionTable pins width a
    let b' ← expressionTable pins width b
    return ⟨a'.table &&& b'.table,by
      intro values
      simp only [BitVec.getLsbD_and,a'.correct,b'.correct,LeanEDA.Expr.eval]⟩
  | .disj a b => do
    let a' ← expressionTable pins width a
    let b' ← expressionTable pins width b
    return ⟨a'.table ||| b'.table,by
      intro values
      simp only [BitVec.getLsbD_or,a'.correct,b'.correct,LeanEDA.Expr.eval]⟩
  | .xor a b => do
    let a' ← expressionTable pins width a
    let b' ← expressionTable pins width b
    return ⟨a'.table ^^^ b'.table,by
      intro values
      simp only [BitVec.getLsbD_xor,a'.correct,b'.correct,LeanEDA.Expr.eval]⟩
  | .mux s a b => do
    let s' ← expressionTable pins width s
    let a' ← expressionTable pins width a
    let b' ← expressionTable pins width b
    return ⟨(s'.table &&& a'.table) ||| ((~~~s'.table) &&& b'.table),by
      intro values
      simp only [BitVec.getLsbD_or,BitVec.getLsbD_and,BitVec.getLsbD_not,
        address_bound pins width values,decide_true,Bool.true_and,
        s'.correct,a'.correct,b'.correct,LeanEDA.Expr.eval]
      cases s.eval values <;> simp⟩

structure CheckedExpression (nodes : Array Backend.Node) (out : Wire)
    (expr : LeanEDA.Expr) : Type where
  correct : ∀ values, Realizes nodes values → values out = expr.eval values

def certifyExpression (nodes : Array Backend.Node) (pins : List Wire)
    (out : Wire) (expr : LeanEDA.Expr) (fuel : Nat) :
    Except String (CheckedExpression nodes out expr × Nat) := do
  if width : pins.length ≤ 6 then
    let table ← expressionTable pins width expr
    let (checked,remaining) ← Lut6Certificate.certifyCell nodes
      ⟨out,pins.toArray,table.table⟩ fuel
    return (⟨by
      intro values realizes
      exact (checked.correct values realizes).symm.trans (table.correct values)⟩,remaining)
  else throw "prefix certificate: more than six expression pins"

/-- A signed source wire. Constants remain literal, even in a local cut. -/
structure Ref where
  wire : Wire
  inverted : Bool := false
  deriving Repr, Inhabited, BEq, Hashable, DecidableEq

def Ref.flip (ref : Ref) : Ref := {ref with inverted := !ref.inverted}

def Ref.expr (ref : Ref) : LeanEDA.Expr :=
  let base := Backend.atom ref.wire
  if ref.inverted then .neg base else base

def Ref.value (ref : Ref) (values : Wire → Bool) : Bool := ref.expr.eval values

theorem Ref.value_of_good {builder : Builder} (good : Good builder)
    {values : Wire → Bool} (realizes : Realizes builder.circuit.nodes values) (ref : Ref) :
    ref.value values = (if ref.inverted then !(values ref.wire) else values ref.wire) := by
  simp only [Ref.value,Ref.expr]
  split <;> simp only [LeanEDA.Expr.eval,atom_eval good realizes]

theorem Ref.flip_value (ref : Ref) (values : Wire → Bool) :
    ref.flip.value values = !(ref.value values) := by
  cases h : ref.inverted <;> simp [Ref.flip,Ref.value,Ref.expr,h,LeanEDA.Expr.eval]

def exprPins : LeanEDA.Expr → List Wire
  | .var wire => [wire]
  | .zero | .one => []
  | .neg a => exprPins a
  | .conj a b | .disj a b | .xor a b => (exprPins a ++ exprPins b).eraseDups
  | .mux s a b => (exprPins s ++ exprPins a ++ exprPins b).eraseDups

def Ref.pins (ref : Ref) : List Wire := exprPins ref.expr

/-- Boolean carry composition.  The propagates may use either XOR or OR. -/
def carry (g p c : Bool) : Bool := g || (p && c)

theorem carry_compose (gh ph gl pl c : Bool) :
    carry (gh || (ph && gl)) (ph && pl) c = carry gh ph (carry gl pl c) := by
  cases gh <;> cases ph <;> cases gl <;> cases pl <;> cases c <;> rfl

theorem carry_or_xor (a b c : Bool) :
    carry (a && b) (a || b) c = carry (a && b) (a ^^ b) c := by
  cases a <;> cases b <;> cases c <;> rfl

theorem carry_majority (a b c : Bool) :
    carry (a && b) (a || b) c = ((a && b) || (a && c) || (b && c)) := by
  cases a <;> cases b <;> cases c <;> rfl

end LeanEDA.PrefixLocalV43
