import Test262IntlCaseDottedHex
import Test262CompoundNumbers

/-!
Run the source's two shifts, two additions and two subtractions
using the same Int32 and binary64 operators as compound assignments.
A pair must give exactly UTF16SurrogatePairToCodePoint.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCaseDotted
open Values Objects


open JsProof.Test262.Compound.ArithmeticNumber (run)
open Text (SurrogatePair pairPoint)
open Strings.Casing (decode)

def arithmetic (h l : Nat) : Option Number := do
  let high ← run (.ofNat h) (.ofNat 10) .shl
  let left ← run high (.ofNat l) .add
  let base ← run (.ofNat 0xd800) (.ofNat 10) .shl
  let diff ← run (.ofNat 0x10000) base .sub
  let right ← run diff (.ofNat 0xdc00) .sub
  run left right .add

def display (n : Nat) := [85,43] ++ digits n
def annotation (h l : Nat) :=
  display (pairPoint h l) ++ [32,61,32] ++ digits h ++ [32] ++ digits l

def shape : Text → Bool
  | [u] => Strings.allowed (display u)
  | [h,l] => decide (SurrogatePair h l) &&
      decide (arithmetic h l = some (.ofNat (pairPoint h l))) &&
      valid (pairPoint h l) && Strings.allowed (annotation h l)
  | _ => false

inductive Message : Text → Nat → Text → Prop where
  | single (n : Nat) : Text.Representable (display n) → Message [n] n (display n)
  | pair (h l : Nat) : SurrogatePair h l →
      arithmetic h l = some (.ofNat (pairPoint h l)) → Rendered (pairPoint h l) →
      Text.Representable (annotation h l) → Message [h,l] (pairPoint h l) (annotation h l)

theorem describe {s} (ok : shape s = true) :
    ∃ x msg, decode s = [x] ∧ Message s x msg := by
  match s with
  | [u] => exact ⟨_,_,rfl,.single u (Strings.allowed_iff.mp ok)⟩
  | [h,l] =>
    rw [shape,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,decide_eq_true_eq,Strings.allowed_iff] at ok
    exact ⟨_,_,(Strings.Casing.Decoded.pair ok.1.1.1 .done).exact,
      .pair h l ok.1.1.1 ok.1.1.2 (rendered ok.1.2) ok.2⟩
  | [] => cases ok
  | _::_::_::_ => cases ok

end JsProof.Test262.IntlCaseDotted
