import ObjectTemporalBinaryDurationArithmetic
import ObjectTemporalSubsecondShiftNumber

/-!
A valid pair of time durations can fail at AddTimeDuration or only at the subsequent representation of balanced slots. Neither an unsupported calculation nor a failed operand conversion counts as either result.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.DurationExcess
open Values (Number Text)
open Values (Number Text)
open DurationTime (fixed sum Sum total balance largest)
open BinaryDuration (result SlotResult)
open Resolution (field Captured save Saved)
open Rounding (orient)
variable {a b c d : Duration} {sub : Bool}

def limit : Nat := 1000000000 * 2^53

inductive Stage where
  | addition | storage
  deriving Lean.ToExpr, DecidableEq

def failure (a : Duration) (sub : Bool) (b : Duration) : Option Stage := do
  guard (a.valid && b.valid && fixed a && fixed b)
  if (total a sub b).natAbs ≥ limit then return .addition
  let c ← sum a sub b
  let .none ← result c | none
  return .storage

inductive Cause (a : Duration) (sub : Bool) (b : Duration) : Stage → Prop where
  | addition : limit ≤ (total a sub b).natAbs → Cause a sub b .addition
  | storage {c : Duration} : Sum a sub b c → SlotResult c none → Cause a sub b .storage

structure Rejected (a : Duration) (sub : Bool) (b : Duration) (whereAt : Stage) : Prop where
  left : a.valid = true ∧ fixed a = true
  right : b.valid = true ∧ fixed b = true
  because : Cause a sub b whereAt

variable {s t : Stage}

theorem rejected (h : failure a sub b = some s) : Rejected a sub b s := by
  unfold failure at h
  obtain ⟨_,g,h⟩ := Exact.next h
  have good := Resolution.guard_true g
  simp only [Bool.and_eq_true] at good
  obtain ⟨⟨⟨la,lb⟩,fa⟩,fb⟩ := good
  refine ⟨⟨la,fa⟩,⟨lb,fb⟩,?_⟩
  split at h
  · next hi => cases h; exact .addition hi
  · obtain ⟨c,u,h⟩ := Exact.next h
    obtain ⟨out,v,h⟩ := Exact.next h
    cases out <;> cases h
    exact .storage (DurationTime.summed u) (BinaryDuration.checked v)

theorem below (h : Sum a sub b c) : (total a sub b).natAbs < limit := by
  rw [← h.exact]
  exact (Duration.within h.valid).2.2.2

theorem unambiguous (h : Cause a sub b s) (k : Cause a sub b t) : s = t := by
  cases h with
  | addition hi =>
    cases k with
    | addition => rfl
    | storage step _ => exact False.elim (Nat.not_lt_of_ge hi (below step))
  | storage step _ =>
    cases k with
    | storage => rfl
    | addition hi => exact False.elim (Nat.not_lt_of_ge hi (below step))

theorem noResult (h : Cause a sub b s) (step : Sum a sub b c)
    (good : SlotResult c (some d)) : False := by
  cases h with
  | addition hi => exact Nat.not_lt_of_ge hi (below step)
  | storage u v => rw [u.unique step] at v; exact BinaryDuration.disjoint v good

theorem crossed (h : Cause a sub b .storage) :
    (total a sub b).natAbs < limit ∧
    ∃ c, BinaryDuration.Rounded (balance (min (largest a) (largest b)) (total a sub b)) c ∧
      limit ≤ c.normalized.natAbs := by
  cases h with
  | storage step out =>
    cases out with
    | range rd hi =>
      rw [step.shape] at rd
      exact ⟨below step,_,rd,hi⟩

end JsProof.Objects.Temporal.DurationExcess
