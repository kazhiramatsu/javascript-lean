import ObjectDateNumber
import ObjectTemporalPayload

/-!
Stage 4 Temporal §14.9.1 and ECMA-262 §21.2.1.1.1.
A valid Date represents an integral millisecond or NaN. Decode its
binary64 value before scaling as a mathematical BigInt. Invalid dates
pass RequireInternalSlot and fail NumberToBigInt with RangeError.
Missing slots fail earlier with TypeError.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Dates.Instant
open Values (Number)

def big (x : Number) : Option Int :=
  match fromNumber x with
  | some (.finite z) => some z
  | _ => none

def ns (millis : Int) := millis * 1000000

def decode (e : Epoch) : Option Int :=
  match e.value with
  | .primitive (.number x) => (big x).map ns
  | _ => none

theorem safe {n : Int} (ok : (Epoch.finite n).Valid) : n.natAbs ≤ 2^53 := by
  have range : -limit ≤ n ∧ n ≤ limit := ok
  have small : limit ≤ Int.ofNat (2^53) := by decide
  cases n with
  | ofNat n => exact Int.ofNat_le.mp (Int.le_trans range.2 small)
  | negSucc n =>
    have bound : Int.ofNat (n+1) ≤ limit := Int.le_of_neg_le_neg range.1
    exact Int.ofNat_le.mp (Int.le_trans bound small)

theorem converted {n : Int} (ok : (Epoch.finite n).Valid) :
    big (.ofInt n) = some n ∧ decode (.finite n) = some (ns n) := by
  have good : big (.ofInt n) = some n := by rw [big,from_exact (safe ok)]
  refine ⟨good,?_⟩
  change (big (.ofInt n)).map ns = _
  rw [good]; rfl

theorem fits {n : Int} (ok : (Epoch.finite n).Valid) :
    (Temporal.Payload.instant (ns n)).valid = true := by
  have range : -limit ≤ n ∧ n ≤ limit := ok
  change Temporal.validInstant (ns n) = true
  have pos : (0 : Int) ≤ 1000000 := by decide
  exact decide_eq_true ⟨Int.mul_le_mul_of_nonneg_right range.1 pos,
    Int.mul_le_mul_of_nonneg_right range.2 pos⟩

variable {S : Type} {w : World S} {i : ObjectId} {self : Value} {A : Type}

/-- Continuations for RangeError and CreateTemporalInstant. -/
def body (error : World S → Step S A) (make : Int → World S → Step S A) : Body S A :=
  fun _ e _ w => match decode e with
    | none => error w
    | some n => make n w

theorem branded {n : Int} (slot : w.internal i = some (.finite n))
    (ok : (Epoch.finite n).Valid) (error : World S → Step S A)
    (make : Int → World S → Step S A) :
    enter w (.object i) [] (body error make) = make (ns n) w := by
  rw [accepted slot,body,(converted ok).2]

theorem invalid (slot : w.internal i = some .invalid) (error : World S → Step S A)
    (make : Int → World S → Step S A) :
    enter w (.object i) [] (body error make) = error w := by
  rw [accepted slot]; rfl

theorem absent (slot : w.slot self = none) (error : World S → Step S A)
    (make : Int → World S → Step S A) :
    enter w self [] (body error make) = some (.typeError,w) :=
  (rejected_iff []).mpr slot _

end JsProof.Objects.Dates.Instant
