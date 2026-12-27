import LeanEDA.Elaborate
import LeanEDA.SourceDependencies
import LeanEDA.WordInputRange

/-! Conservative source-equation ranges. The executable pass reads canonical
declaration/equation maps and independent SourceExpr syntax. Unsupported,
stateful, cyclic or resource-invalid definitions contribute no assumptions.
Only an exact matching requested width can consume a stored named bound. -/
namespace LeanEDA.SourceRange
open Elab SourceSizing SourceDependencies

abbrev Bounds := Std.HashMap String (Nat × Nat)

def lookup (bounds : Bounds) : WordInputRange.InputBounds := fun width name =>
  match bounds[name]? with
  | some (storedWidth, upper) => if storedWidth = width then upper else 2^width
  | none => 2^width

def BoundsSound (env : ValueEnv) (bounds : Bounds) : Prop :=
  WordInputRange.InputSound env (lookup bounds)

def types (declarations : Std.HashMap String Signal) : TypeEnv := fun name =>
  match declarations[name]? with
  | some declaration => ⟨declaration.width, declaration.signed⟩
  | none => ⟨0, false⟩

def widthOK (width : Nat) : Bool := 0 < width && width ≤ 4096

def constantOK (constant : SourceConst) : Bool := widthOK constant.ty.width

mutual
/-- Check children and literal metadata before evaluating a computed type.
In particular an oversized explicit coercion-width literal never reaches its
modular interpretation or a large power-of-two allocation. -/
def widthsOK (sourceTypes : TypeEnv) (expr : SourceExpr) : Bool :=
  let children := match expr with
    | .ident _ | .literal _ _ | .unsized _ => true
    | .binary _ a b | .xnor _ a b | .compare _ a b | .shift _ _ a b
    | .logical _ a b | .indexExpr a b => widthsOK sourceTypes a && widthsOK sourceTypes b
    | .unary _ a | .signed _ a | .cast _ a | .coerce _ _ a | .reduce _ a =>
      widthsOK sourceTypes a
    | .coerceSized value literalWidth _ a =>
      if constantOK ⟨value, some literalWidth⟩ then widthsOK sourceTypes a else false
    | .mux condition yes no => widthsOK sourceTypes condition &&
      widthsOK sourceTypes yes && widthsOK sourceTypes no
    | .concat xs => listWidthsOK sourceTypes xs
    | .replicate count a => if constantOK count then widthsOK sourceTypes a else false
    | .slice a high low =>
      if constantOK high && constantOK low then widthsOK sourceTypes a else false
  if children then widthOK (expr.ty sourceTypes).width else false
termination_by structural expr

def listWidthsOK (sourceTypes : TypeEnv) : List SourceExpr → Bool
  | [] => true
  | expr :: rest => widthsOK sourceTypes expr && listWidthsOK sourceTypes rest
termination_by structural xs => xs
end

mutual
/-- Avoid unbounded temporary allocations in the independent constant evaluator.
The standard Nat-based left shift allocates before BitVec truncation. Excluding
left shifts recursively prevents a closed outer expression from hiding one.
Such expressions still use the ordinary conservative transfer functions. -/
def closedEvalOK : SourceExpr → Bool
  | .ident _ | .literal _ _ | .unsized _ => true
  | .shift true _ _ _ => false
  | .binary _ a b | .xnor _ a b | .compare _ a b | .shift false _ a b
  | .logical _ a b | .indexExpr a b => closedEvalOK a && closedEvalOK b
  | .unary _ a | .signed _ a | .cast _ a | .coerce _ _ a
  | .coerceSized _ _ _ a | .reduce _ a | .replicate _ a | .slice a _ _ => closedEvalOK a
  | .mux condition yes no => closedEvalOK condition && closedEvalOK yes && closedEvalOK no
  | .concat xs => listClosedEvalOK xs
termination_by structural expr => expr

def listClosedEvalOK : List SourceExpr → Bool
  | [] => true
  | expr :: rest => closedEvalOK expr && listClosedEvalOK rest
termination_by structural xs => xs
end

/-- Safe closed source expressions may be evaluated using the independent
source semantics. Source dependency congruence justifies the exact result;
the structural guard also prevents oversized left-shift temporary values. -/
def withClosed (sourceTypes : TypeEnv) (expr : SourceExpr)
    (cw : Nat) (cs : Option Bool) (fallback : Nat) : Nat :=
  if dependencies expr == [] && closedEvalOK expr then
    (expr.eval sourceTypes (fun _ _ => 0) cw cs).toNat + 1
  else fallback

mutual
/-- The mathematical transfer is total. Runtime entry points call it only
after widthsOK, so malformed huge widths are skipped before any power. -/
def upper (sourceTypes : TypeEnv) (bounds : Bounds) (expr : SourceExpr)
    (cw : Nat) (cs : Option Bool) : Nat :=
  let w := expr.width sourceTypes cw
  let sign := expr.sign sourceTypes cs
  let fallback := match expr with
    | .ident name => WordRange.resizeBound (sourceTypes name).width w sign
        (lookup bounds (sourceTypes name).width name)
    | .literal width value => WordRange.resizeBound width w sign (value % 2^width + 1)
    | .unsized value => WordRange.resizeBound (unsizedWidth value) w sign
        (value % 2^(unsizedWidth value) + 1)
    | .binary .band a b => min
        (WordRange.resizeBound (a.width sourceTypes w) w sign (upper sourceTypes bounds a w (some sign)))
        (WordRange.resizeBound (b.width sourceTypes w) w sign (upper sourceTypes bounds b w (some sign)))
    | .mux _ yes no => max
        (WordRange.resizeBound (yes.width sourceTypes w) w sign (upper sourceTypes bounds yes w (some sign)))
        (WordRange.resizeBound (no.width sourceTypes w) w sign (upper sourceTypes bounds no w (some sign)))
    | .signed requested inner => WordRange.resizeBound (inner.width sourceTypes 0) w
        (requested && cs.getD true) (upper sourceTypes bounds inner 0 none)
    | .cast target inner => WordRange.resizeBound target w false
        (WordRange.resizeBound (inner.width sourceTypes target) target (inner.sign sourceTypes none)
          (upper sourceTypes bounds inner target none))
    | .coerce target storedSign inner => WordRange.resizeBound target w (storedSign && cs.getD true)
        (WordRange.resizeBound (inner.width sourceTypes target) target (inner.sign sourceTypes none)
          (upper sourceTypes bounds inner target none))
    | .coerceSized value literalWidth storedSign inner =>
        let target := (SourceConst.mk value (some literalWidth)).eval
        WordRange.resizeBound target w (storedSign && cs.getD true)
          (WordRange.resizeBound (inner.width sourceTypes target) target (inner.sign sourceTypes none)
            (upper sourceTypes bounds inner target none))
    | .unary .lnot _ | .compare .. | .logical .. | .reduce .. | .indexExpr .. =>
        min 2 (2^w)
    | .concat xs => min (concatUpper sourceTypes bounds xs) (2^w)
    | .slice _ high low => min (2^(high.eval-low.eval+1)) (2^w)
    | _ => 2^w
  withClosed sourceTypes expr cw cs fallback
termination_by structural expr

def concatUpperFrom (sourceTypes : TypeEnv) (bounds : Bounds) :
    List SourceExpr → Nat → Nat
  | [], upper => upper
  | expr :: rest, upper => concatUpperFrom sourceTypes bounds rest
      ((upper - 1) * 2^(expr.width sourceTypes 0) + SourceRange.upper sourceTypes bounds expr 0 none)
termination_by structural xs => xs

def concatUpper (sourceTypes : TypeEnv) (bounds : Bounds) : List SourceExpr → Nat
  | [] => 1
  | expr :: rest => concatUpperFrom sourceTypes bounds rest (upper sourceTypes bounds expr 0 none)
termination_by structural xs => xs
end

def assignmentUpper? (sourceTypes : TypeEnv) (bounds : Bounds)
    (expr : SourceExpr) (width : Nat) : Option Nat :=
  if widthOK width && widthsOK sourceTypes expr then
    some (min (upper sourceTypes bounds expr width none) (2^width))
  else none

structure Definition where
  name : String
  width : Nat
  expr : SourceExpr
  deriving Repr

def definition? (declarations : Std.HashMap String Signal)
    (equations : Std.HashMap String Equation) (name : String) : Option Definition :=
  match declarations[name]?, equations[name]? with
  | some declaration, some equation =>
    if declaration.dir == some .input || equation.clock.isSome then none
    else match SourceExpr.ofRTL equation.rhs with
      | none => none
      | some expr =>
        if widthOK declaration.width && widthsOK (types declarations) expr then
          some ⟨name, declaration.width, expr⟩
        else none
  | _, _ => none

def collect (declarations : Std.HashMap String Signal)
    (equations : Std.HashMap String Equation) (names : List String) : List Definition :=
  names.filterMap (definition? declarations equations)

/-- Non-collected names retain a full-domain contract and do not block
propagation. A dependency on a pending collectible definition must wait. -/
def ready (pending : List String) (definition : Definition) : Bool :=
  (dependencies definition.expr).all fun name => !pending.contains name

def selectReady (pending : List String) : List Definition → Option (Definition × List Definition)
  | [] => none
  | definition :: rest =>
    if ready pending definition then some (definition, rest)
    else do
      let (next, remaining) ← selectReady pending rest
      return (next, definition :: remaining)

def publish (sourceTypes : TypeEnv) (bounds : Bounds) (definition : Definition) : Bounds :=
  match assignmentUpper? sourceTypes bounds definition.expr definition.width with
  | some upper => bounds.insert definition.name (definition.width, upper)
  | none => bounds

structure BuildResult where
  bounds : Bounds
  processed : Nat
  remaining : Nat

def schedule (sourceTypes : TypeEnv) : Nat → List Definition → Bounds → BuildResult
  | 0, pending, bounds => ⟨bounds, 0, pending.length⟩
  | fuel + 1, pending, bounds =>
    match selectReady (pending.map Definition.name) pending with
    | none => ⟨bounds, 0, pending.length⟩
    | some (definition, rest) =>
      let result := schedule sourceTypes fuel rest (publish sourceTypes bounds definition)
      {result with processed := result.processed + 1}
termination_by structural fuel => fuel

def buildNamed (declarations : Std.HashMap String Signal)
    (equations : Std.HashMap String Equation) (names : List String) : BuildResult :=
  let definitions := collect declarations equations names.eraseDups
  schedule (types declarations) definitions.length definitions {}

def buildDetailed (declarations : Std.HashMap String Signal)
    (equations : Std.HashMap String Equation) : BuildResult :=
  buildNamed declarations equations (equations.toList.map Prod.fst)

def build (declarations : Std.HashMap String Signal)
    (equations : Std.HashMap String Equation) : Bounds :=
  (buildDetailed declarations equations).bounds

/-- Only the exact executable result can be installed in a synthesis context.
The numerical source-model theorem is established separately in the proofs. -/
structure Certified (declarations : Std.HashMap String Signal)
    (equations : Std.HashMap String Equation) where
  bounds : Bounds
  correct : bounds = build declarations equations

def certify (declarations : Std.HashMap String Signal)
    (equations : Std.HashMap String Equation) : Certified declarations equations :=
  ⟨build declarations equations, rfl⟩

def optionalBounds {declarations : Std.HashMap String Signal}
    {equations : Std.HashMap String Equation} :
    Option (Certified declarations equations) → WordInputRange.InputBounds
  | none => fun width _ => 2^width
  | some certified => lookup certified.bounds

end LeanEDA.SourceRange
