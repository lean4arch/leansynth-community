import Lean

/-!
Executable, kernel-checked Boolean templates used by the synthesizer.
The frontend and DAG emitter have separate validation boundaries; the theorems
here establish the semantics of the actual simplification/mapping templates.
-/
namespace LeanEDA

inductive Expr where
  | var : Nat → Expr
  | zero
  | one
  | neg : Expr → Expr
  | conj : Expr → Expr → Expr
  | disj : Expr → Expr → Expr
  | xor : Expr → Expr → Expr
  | mux : Expr → Expr → Expr → Expr
  deriving Repr, Inhabited, BEq, DecidableEq

def Expr.eval (env : Nat → Bool) : Expr → Bool
  | .var i => env i
  | .zero => false
  | .one => true
  | .neg a => !(a.eval env)
  | .conj a b => a.eval env && b.eval env
  | .disj a b => a.eval env || b.eval env
  | .xor a b => a.eval env ^^ b.eval env
  | .mux s a b => if s.eval env then a.eval env else b.eval env

def mkNot : Expr → Expr
  | .zero => .one
  | .one => .zero
  | .neg a => a
  | a => .neg a

def foldAnd : Expr → Expr → Expr
  | .zero, _ => .zero
  | _, .zero => .zero
  | .one, b => b
  | a, .one => a
  | a, b => .conj a b

def foldOr : Expr → Expr → Expr
  | .one, _ => .one
  | _, .one => .one
  | .zero, b => b
  | a, .zero => a
  | a, b => .disj a b

def foldXor : Expr → Expr → Expr
  | .zero, b => b
  | a, .zero => a
  | .one, b => mkNot b
  | a, .one => mkNot a
  | a, b => .xor a b

def mkAnd (a b : Expr) : Expr :=
  if a = b then a
  else if a = .neg b then .zero
  else if b = .neg a then .zero
  else foldAnd a b

def mkOr (a b : Expr) : Expr :=
  if a = b then a
  else if a = .neg b then .one
  else if b = .neg a then .one
  else foldOr a b

def mkXor (a b : Expr) : Expr :=
  if a = b then .zero
  else if a = .neg b then .one
  else if b = .neg a then .one
  else foldXor a b

def foldMux : Expr → Expr → Expr → Expr
  | .zero, _, b => b
  | .one, a, _ => a
  | s, .one, .zero => s
  | s, .zero, .one => mkNot s
  | s, a, b => .mux s a b

def mkMux (s a b : Expr) : Expr :=
  if a = b then a else foldMux s a b

@[simp] theorem eval_mkNot (env : Nat → Bool) (a : Expr) :
    (mkNot a).eval env = !(a.eval env) := by
  cases a <;> simp [mkNot, Expr.eval]

@[simp] theorem eval_foldAnd (env : Nat → Bool) (a b : Expr) :
    (foldAnd a b).eval env = (a.eval env && b.eval env) := by
  cases a <;> cases b <;> simp [foldAnd, Expr.eval]

@[simp] theorem eval_foldOr (env : Nat → Bool) (a b : Expr) :
    (foldOr a b).eval env = (a.eval env || b.eval env) := by
  cases a <;> cases b <;> simp [foldOr, Expr.eval]

@[simp] theorem eval_foldXor (env : Nat → Bool) (a b : Expr) :
    (foldXor a b).eval env = (a.eval env ^^ b.eval env) := by
  cases a <;> cases b <;> simp [foldXor, Expr.eval]

@[simp] theorem eval_mkAnd (env : Nat → Bool) (a b : Expr) :
    (mkAnd a b).eval env = (a.eval env && b.eval env) := by
  unfold mkAnd
  split
  · next h => simp [h]
  · split
    · next h => simp [h, Expr.eval]
    · split
      · next h => simp [h, Expr.eval]
      · exact eval_foldAnd env a b

@[simp] theorem eval_mkOr (env : Nat → Bool) (a b : Expr) :
    (mkOr a b).eval env = (a.eval env || b.eval env) := by
  unfold mkOr
  split
  · next h => simp [h]
  · split
    · next h => simp [h, Expr.eval]
    · split
      · next h => simp [h, Expr.eval]
      · exact eval_foldOr env a b

@[simp] theorem eval_mkXor (env : Nat → Bool) (a b : Expr) :
    (mkXor a b).eval env = (a.eval env ^^ b.eval env) := by
  unfold mkXor
  split
  · next h => simp [h, Expr.eval]
  · split
    · next h => simp [h, Expr.eval]
    · split
      · next h => simp [h, Expr.eval]
      · exact eval_foldXor env a b

private theorem xor_eq_not_decide (a b : Bool) :
    (a ^^ b) = !decide (a = b) := by
  cases a <;> cases b <;> rfl

@[simp] theorem eval_foldMux (env : Nat → Bool) (s a b : Expr) :
    (foldMux s a b).eval env = (if s.eval env then a.eval env else b.eval env) := by
  cases s <;> cases a <;> cases b <;> simp [foldMux, Expr.eval, xor_eq_not_decide]

@[simp] theorem eval_mkMux (env : Nat → Bool) (s a b : Expr) :
    (mkMux s a b).eval env = (if s.eval env then a.eval env else b.eval env) := by
  unfold mkMux
  split
  · next h => simp [h]
  · exact eval_foldMux env s a b

def simplify : Expr → Expr
  | .var i => .var i
  | .zero => .zero
  | .one => .one
  | .neg a => mkNot (simplify a)
  | .conj a b => mkAnd (simplify a) (simplify b)
  | .disj a b => mkOr (simplify a) (simplify b)
  | .xor a b => mkXor (simplify a) (simplify b)
  | .mux s a b => mkMux (simplify s) (simplify a) (simplify b)

theorem simplify_correct (env : Nat → Bool) (e : Expr) :
    (simplify e).eval env = e.eval env := by
  induction e <;> simp [simplify, Expr.eval, *]

inductive Nand where
  | var : Nat → Nand
  | zero
  | one
  | gate : Nand → Nand → Nand
  deriving Repr, Inhabited, BEq, DecidableEq

def Nand.eval (env : Nat → Bool) : Nand → Bool
  | .var i => env i
  | .zero => false
  | .one => true
  | .gate a b => !(a.eval env && b.eval env)

def nNot (a : Nand) : Nand := .gate a a
def nAnd (a b : Nand) : Nand := nNot (.gate a b)
def nOr (a b : Nand) : Nand := .gate (nNot a) (nNot b)
def nXor (a b : Nand) : Nand :=
  let t := Nand.gate a b
  .gate (.gate a t) (.gate b t)
def nMux (s a b : Nand) : Nand :=
  .gate (.gate s a) (.gate (nNot s) b)

@[simp] theorem eval_nNot (env : Nat → Bool) (a : Nand) :
    (nNot a).eval env = !(a.eval env) := by
  simp [nNot, Nand.eval]

@[simp] theorem eval_nAnd (env : Nat → Bool) (a b : Nand) :
    (nAnd a b).eval env = (a.eval env && b.eval env) := by
  simp [nAnd, nNot, Nand.eval]

@[simp] theorem eval_nOr (env : Nat → Bool) (a b : Nand) :
    (nOr a b).eval env = (a.eval env || b.eval env) := by
  simp only [nOr, nNot, Nand.eval]
  cases (a.eval env) <;> cases (b.eval env) <;> decide

@[simp] theorem eval_nXor (env : Nat → Bool) (a b : Nand) :
    (nXor a b).eval env = (a.eval env ^^ b.eval env) := by
  simp only [nXor, Nand.eval]
  cases (a.eval env) <;> cases (b.eval env) <;> decide

@[simp] theorem eval_nMux (env : Nat → Bool) (s a b : Nand) :
    (nMux s a b).eval env = (if s.eval env then a.eval env else b.eval env) := by
  simp only [nMux, nNot, Nand.eval]
  cases (s.eval env) <;> cases (a.eval env) <;> cases (b.eval env) <;> decide

def lower : Expr → Nand
  | .var i => .var i
  | .zero => .zero
  | .one => .one
  | .neg a => nNot (lower a)
  | .conj a b => nAnd (lower a) (lower b)
  | .disj a b => nOr (lower a) (lower b)
  | .xor a b => nXor (lower a) (lower b)
  | .mux s a b => nMux (lower s) (lower a) (lower b)

theorem lower_correct (env : Nat → Bool) (e : Expr) :
    (lower e).eval env = e.eval env := by
  induction e <;> simp [lower, Expr.eval, Nand.eval, *]

def compile (e : Expr) : Nand := lower (simplify e)

theorem compile_correct (env : Nat → Bool) (e : Expr) :
    (compile e).eval env = e.eval env := by
  rw [compile, lower_correct, simplify_correct]

/-- An instantiation of a verified template over arbitrary existing wire values. -/
theorem template_correct (wireValues : Nat → Bool) (ports : Nat → Nat) (e : Expr) :
    (compile e).eval (fun i => wireValues (ports i)) =
      e.eval (fun i => wireValues (ports i)) :=
  compile_correct _ _

end LeanEDA
