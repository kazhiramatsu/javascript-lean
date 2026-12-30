import Test262IntlFormatLex
import ObjectIntlFormatSettings
import Test262Decimal

/-!
Translate exact decimal coefficients and fractional scales. BigInt
literal negation is integer negation. The Number path rounds once to
binary64 and keeps negative zero.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFormat
open Values Objects


open Intl.Format (Input)

def Literal.input : Literal → Input
  | .real neg n places =>
      .number (.fromMagnitude neg (Decimal.rank (n*Decimal.scale) (10^places)))
  | .big neg n => .big (if neg then -(Int.ofNat n) else Int.ofNat n)
  | .infinity neg => .number (if neg then .negInfinity else .posInfinity)
  | .nan => .number .nan

inductive Denotes : Literal → Input → Prop where
  | real : Decimal.Rounded neg n (10^places) y → Denotes (.real neg n places) (.number y)
  | big : Denotes (.big neg n) (.big (if neg then -(Int.ofNat n) else Int.ofNat n))
  | neg : Denotes (.infinity true) (.number .negInfinity)
  | pos : Denotes (.infinity false) (.number .posInfinity)
  | nan : Denotes .nan (.number .nan)

theorem denotes (x : Literal) : Denotes x x.input := by
  cases x with
  | nan => exact .nan
  | infinity b => cases b;exact .pos;exact .neg
  | big => exact .big
  | real neg n k =>
    have nz := Nat.pow_pos (by decide : 0 < 10) (n:=k)
    exact .real ⟨nz,_,Decimal.rank_nearest _ nz,rfl⟩

def isBig : Literal → Bool
  | .big .. => true
  | _ => false

def valid (m : Mode) (x : Literal) := decide (isBig x = decide (m = .big))

def Admits (m : Mode) (x : Input) :=
  if m = .big then ∃ z, x = .big z else ∃ n, x = .number n

theorem typed {m x} (ok : valid m x = true) : Admits m x.input := by
  cases m <;> cases x <;> first | exact ⟨_,rfl⟩ | cases ok
end JsProof.Test262.IntlFormat
