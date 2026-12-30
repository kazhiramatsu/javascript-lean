import ValueDomain

/-!
Finite source vocabulary for the accepted decimal literals.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFirstDay
open Values


inductive Scalar where
  | zero | one | two | three | four | five | six | seven | hundred | thousand
  deriving Repr, Lean.ToExpr, DecidableEq

def Scalar.val : Scalar → Nat
  | .zero => 0 | .one => 1 | .two => 2 | .three => 3 | .four => 4
  | .five => 5 | .six => 6 | .seven => 7 | .hundred => 100 | .thousand => 1000

def Scalar.raw : Scalar → Text
  | .hundred => [49,48,48]
  | .thousand => [49,48,48,48]
  | n => [n.val + 48]

def Scalar.read : Nat → Option Scalar
  | 0 => some .zero | 1 => some .one | 2 => some .two | 3 => some .three
  | 4 => some .four | 5 => some .five | 6 => some .six | 7 => some .seven
  | 100 => some .hundred | 1000 => some .thousand | _ => none

inductive Input where
  | text (s : Text)
  | number (n : Scalar) | big (n : Scalar)
  | flag (b : Bool) | null | nan | infinity | negativeZero
  deriving Repr, Lean.ToExpr

def Input.datum : Input → Datum
  | .text s => .text s
  | .number n => .number (.ofNat n.val)
  | .big n => .big n.val
  | .flag b => .flag b
  | .null => .null
  | .nan => .number .nan
  | .infinity => .number .posInfinity
  | .negativeZero => .number .negZero
end JsProof.Test262.IntlFirstDay
