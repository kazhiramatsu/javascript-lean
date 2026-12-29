import Test262ForOfResizeCodec
import Test262TypedArrayIndexFill

/-!
Prove inclusion of a scalar in an independently reduced codec interval.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSetTarget
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayResize (format)
open ForOf.Resize (scalar conversion)
open TypedArrayIndex (exactCell)

def segment (e : Element) (base : Nat) : Nat → Bool
  | 0 => true
  | k+1 => exactCell e (scalar e (base+k)) && segment e base k

theorem contains {e : Element} {base n i : Nat} (done : segment e base n = true)
    (lo : base ≤ i) (hi : i < base+n) : exactCell e (scalar e i) = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_of_le lo hi)
  | succ k ih =>
    obtain ⟨here,rest⟩ := Bool.and_eq_true_iff.mp done
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with eq|lt
    · rw [eq];exact here
    exact ih rest lt
end JsProof.Test262.TypedRABSetTarget
