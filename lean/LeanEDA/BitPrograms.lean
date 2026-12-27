import LeanEDA.Logic

/-! Shared executable bit programs. Both the production DAG builder and the
Boolean interpretation instantiate these definitions; there is no duplicate
ripple/comparison loop in the proof layer. Inputs are least-significant-bit first.
The backend resizes its two operands to equal lengths before calling a program. -/
namespace LeanEDA

/-- Natural value of a hardware bit. Shared by runtime bus semantics and proofs. -/
def boolNat (b : Bool) : Nat := if b then 1 else 0

/-- The value of an LSB-first bit list. Shared by actual buses and word proofs. -/
def bitsValue : List Bool → Nat
  | [] => 0
  | b :: bs => boolNat b + 2 * bitsValue bs

end LeanEDA

namespace LeanEDA.BitPrograms

structure Ops (m : Type → Type) (α : Type) where
  fullAdder : α → α → α → m (α × α)
  lessStep : α → α → α → m α
  mux : α → α → α → m α

def sumTemplate (a b c : LeanEDA.Expr) : LeanEDA.Expr := .xor (.xor a b) c

def carryTemplate (a b c : LeanEDA.Expr) : LeanEDA.Expr :=
  .disj (.conj a b) (.conj (.xor a b) c)

def lessTemplate (a b previous : LeanEDA.Expr) : LeanEDA.Expr :=
  .disj (.conj (.neg a) b) (.conj (.neg (.xor a b)) previous)

def boolOps : Ops Id Bool where
  fullAdder a b c := pure ((a ^^ b) ^^ c, (a && b) || ((a ^^ b) && c))
  lessStep a b previous := pure ((!a && b) || (!(a ^^ b) && previous))
  mux s a b := pure (if s then a else b)

def rippleM {m : Type → Type} [Monad m] (ops : Ops m α) :
    List α → List α → α → m (List α × α)
  | [], [], carry => pure ([], carry)
  | a :: as, b :: bs, carry => do
    let (sum, next) ← ops.fullAdder a b carry
    let (tail, last) ← rippleM ops as bs next
    return (sum :: tail, last)
  | _, _, carry => pure ([], carry)

def lessM {m : Type → Type} [Monad m] (ops : Ops m α) :
    List α → List α → α → m α
  | [], [], previous => pure previous
  | a :: as, b :: bs, previous => do
    let next ← ops.lessStep a b previous
    lessM ops as bs next
  | _, _, previous => pure previous

def selectM {m : Type → Type} [Monad m] (ops : Ops m α) (select : α) :
    List α → List α → m (List α)
  | [], [] => pure []
  | a :: as, b :: bs => do
    let bit ← ops.mux select a b
    let tail ← selectM ops select as bs
    return bit :: tail
  | _, _ => pure []

end LeanEDA.BitPrograms
