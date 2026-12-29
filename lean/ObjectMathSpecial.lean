import ObjectMathRound

/-! ECMA-262 2025 §21.3.2. Sign and magnitude determine the exact
special cases, independent of implementation approximations. A
positive finite square root needs its own numeric rule and never
enters an implementation-approximated branch. -/
set_option backward.match.sparseCases false
set_option exponentiation.threshold 4096
namespace JsProof.Values.MathSpecial
open MathIntegral (scale)

inductive Region where
  | nan
  | zero (negative : Bool)
  | inner (negative : Bool)
  | unit (negative : Bool)
  | outer (negative : Bool)
  | infinite (negative : Bool)
  deriving Repr, Lean.ToExpr, DecidableEq

def region : Number → Region
  | .nan => .nan
  | .signed s m =>
    if m.val = Binary64.infinity then .infinite s
    else
      let n := Binary64.units m.val
      if n = 0 then .zero s
      else if n < scale then .inner s
      else if n = scale then .unit s
      else .outer s

inductive Op where
  | abs | acos | acosh | asin | asinh | atan | atanh
  | cbrt | cos | cosh | exp | expm1 | log | log1p
  | sign | sin | sinh | sqrt | tan | tanh
  deriving Repr, Lean.ToExpr, DecidableEq

inductive Decision where
  | nan | keep | magnitude | zero
  | one (negative : Bool)
  | infinity (negative : Bool)
  | approximate | root
  deriving Repr, Lean.ToExpr, DecidableEq

def atZero : Op → Decision
  | .abs => .zero
  | .acos => .approximate
  | .acosh => .nan
  | .cos | .cosh | .exp => .one false
  | .log => .infinity true
  | .asin | .asinh | .atan | .atanh | .cbrt | .expm1 | .log1p
  | .sign | .sin | .sinh | .sqrt | .tan | .tanh => .keep

def atInfinity (s : Bool) : Op → Decision
  | .abs | .cosh => .infinity false
  | .acos | .asin | .atanh | .cos | .sin | .tan => .nan
  | .acosh | .log | .log1p | .sqrt => if s then .nan else .keep
  | .asinh | .cbrt | .sinh => .keep
  | .exp => if s then .zero else .keep
  | .expm1 => if s then .one true else .keep
  | .sign | .tanh => .one s
  | .atan => .approximate

def away (s : Bool) : Op → Decision
  | .abs => .magnitude
  | .sign => .one s
  | .acosh | .log => if s then .nan else .approximate
  | .sqrt => if s then .nan else .root
  | _ => .approximate

def route (op : Op) : Region → Decision
  | .nan => .nan
  | .zero _ => atZero op
  | .infinite s => atInfinity s op
  | .inner s => if op = .acosh then .nan else away s op
  | .unit s =>
    match op with
    | .acos => if s then .approximate else .zero
    | .acosh | .log => if s then .nan else .zero
    | .atanh => .infinity s
    | .log1p => if s then .infinity true else .approximate
    | _ => away s op
  | .outer s =>
    match op with
    | .acos | .asin | .atanh => .nan
    | .log1p => if s then .nan else .approximate
    | _ => away s op

def magnitude : Number → Number
  | .nan => .nan
  | .signed _ m => .signed false m

def signed (s : Bool) (n : Number) := if s then n.negate else n

def resolve (x : Number) : Decision → Option Number
  | .nan => some .nan
  | .keep => some x
  | .magnitude => some (magnitude x)
  | .zero => some .posZero
  | .one s => some (signed s (.ofNat 1))
  | .infinity s => some (signed s .posInfinity)
  | .approximate | .root => none

def eval (m : Op) (x : Number) := resolve x (route m (region x))

end JsProof.Values.MathSpecial
