import LeanEDA.Frontend
import Init.Data.BitVec.Lemmas

/-!
The actual balanced register-file read plan used by the elaborator. Leaves are
source word names; internal nodes select one address bit. `certify` carries a
parameterized lookup theorem, and the emitted RTL is obtained from that same
certified tree, rather than from a second implementation.
-/
namespace LeanEDA.BalancedReadV62

inductive Tree where
  | leaf : String → Tree
  | branch : Nat → Tree → Tree → Tree
  deriving Repr, Inhabited

def Tree.eval (read : String → α) (select : Nat → Bool) : Tree → α
  | .leaf name => read name
  | .branch bit low high =>
    if select bit then high.eval read select else low.eval read select

def Tree.emit (address : RTL.Expr) : Tree → RTL.Expr
  | .leaf name => .ident name
  | .branch bit low high =>
    .mux (.index address (.lit bit none)) (high.emit address) (low.emit address)

def Tree.height : Tree → Nat
  | .leaf _ => 0
  | .branch _ low high => 1 + max low.height high.height

def Tree.leaves : Tree → Nat
  | .leaf _ => 1
  | .branch _ low high => low.leaves + high.leaves

def build (words : Nat → String) : Nat → Nat → Tree
  | 0, base => .leaf (words base)
  | bits+1, base => .branch bits
    (build words bits base) (build words bits (base+2^bits))

def prefixValue : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | bits+1, select => (if select bits then 2^bits else 0) + prefixValue bits select

theorem build_eval (words : Nat → String) (read : String → α)
    (bits base : Nat) (select : Nat → Bool) :
    (build words bits base).eval read select = read (words (base + prefixValue bits select)) := by
  induction bits generalizing base with
  | zero => simp [build,Tree.eval,prefixValue]
  | succ bits ih =>
    simp only [build,Tree.eval,prefixValue]
    split <;> simp_all [ih,Nat.add_assoc]

theorem prefixValue_congr (bits : Nat) (a b : Nat → Bool)
    (agree : ∀ i, i < bits → a i = b i) : prefixValue bits a = prefixValue bits b := by
  induction bits with
  | zero => rfl
  | succ bits ih =>
    simp only [prefixValue]
    rw [agree bits (by omega), ih (fun i hi => agree i (by omega))]

theorem prefixValue_toNat (address : BitVec bits) :
    prefixValue bits address.getLsbD = address.toNat := by
  induction bits with
  | zero =>
    have bound := address.isLt
    simp only [Nat.pow_zero] at bound
    simp only [prefixValue]
    omega
  | succ bits ih =>
    have lower : prefixValue bits address.getLsbD = (address.setWidth bits).toNat := by
      rw [prefixValue_congr bits address.getLsbD (address.setWidth bits).getLsbD
        (by intro i hi; simp [BitVec.getLsbD_setWidth,hi])]
      exact ih (address.setWidth bits)
    have decomposition := congrArg BitVec.toNat (BitVec.cons_msb_setWidth address)
    rw [BitVec.toNat_cons'] at decomposition
    simp only [prefixValue,lower]
    have last : address.getLsbD bits = address.msb := by
      simp [BitVec.msb,BitVec.getMsbD]
    rw [last]
    cases h : address.msb <;> simpa [h,Nat.shiftLeft_eq] using decomposition

theorem build_height (words : Nat → String) (bits base : Nat) :
    (build words bits base).height = bits := by
  induction bits generalizing base with
  | zero => rfl
  | succ bits ih => simp [build,Tree.height,ih,Nat.add_comm]

theorem build_leaves (words : Nat → String) (bits base : Nat) :
    (build words bits base).leaves = 2^bits := by
  induction bits generalizing base with
  | zero => rfl
  | succ bits ih => simp [build,Tree.leaves,ih,Nat.pow_succ,Nat.mul_two]

structure Program (words : Array String) (bits : Nat) where
  tree : Tree
  height : tree.height = bits
  leaves : tree.leaves = 2^bits
  correct : ∀ (width : Nat) (address : BitVec bits) (read : String → BitVec width),
    tree.eval read address.getLsbD = read (words[address.toNat]?.getD "")

def certify (words : Array String) (bits : Nat) : Program words bits where
  tree := build (fun i => words[i]?.getD "") bits 0
  height := build_height _ _ _
  leaves := build_leaves _ _ _
  correct := by
    intro width address read
    rw [build_eval,prefixValue_toNat]
    simp

def Program.emit (program : Program words bits) (address : RTL.Expr) : RTL.Expr :=
  program.tree.emit address

/-- A semantics bridge for the exact emitted RTL. Any RTL interpretation that
agrees on the leaves and on these one-bit muxes agrees with the read-plan
interpretation. Original RTL-to-netlist CEC remains a separate admission gate. -/
theorem emit_eval (tree : Tree) (address : RTL.Expr) (select : Nat → Bool)
    (read : String → α) (evaluate : RTL.Expr → α)
    (leaf : ∀ name, evaluate (.ident name) = read name)
    (mux : ∀ bit yes no,
      evaluate (.mux (.index address (.lit bit none)) yes no) =
        if select bit then evaluate yes else evaluate no) :
    evaluate (tree.emit address) = tree.eval read select := by
  induction tree with
  | leaf name => exact leaf name
  | branch bit low high ihlow ihhigh =>
    simp [Tree.emit,Tree.eval,mux,ihlow,ihhigh]

theorem Program.emitted_correct (program : Program words bits)
    (address : RTL.Expr) (value : BitVec bits) (read : String → BitVec width)
    (evaluate : RTL.Expr → BitVec width)
    (leaf : ∀ name, evaluate (.ident name) = read name)
    (mux : ∀ bit yes no,
      evaluate (.mux (.index address (.lit bit none)) yes no) =
        if value.getLsbD bit then evaluate yes else evaluate no) :
    evaluate (program.emit address) = read (words[value.toNat]?.getD "") := by
  rw [Program.emit,emit_eval _ _ _ _ _ leaf mux]
  exact program.correct width value read

end LeanEDA.BalancedReadV62
