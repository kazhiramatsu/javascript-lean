import ObjectTemporalSubsecondShiftSpan
import ObjectTemporalBinaryDurationArithmetic

/-!
Separate both unrounded mathematical sums from their binary64 slot values. Formatting and the next operation start from the stored value. The two operations can produce different exact totals yet allocate equal slots.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.DurationRoundedSum
open Values (Number Text)
open Resolution (field Captured save Saved)
open DurationTime (sum Sum)
open SubsecondShift (maximum)
open Rounding (orient)
variable {a b d : Duration} {sub : Bool}

def single (us : Int) : Duration := {microseconds := us}

def loses (a : Duration) (sub : Bool) (b d : Duration) : Bool :=
  (sum a sub b).any fun exact =>
    decide (save exact = some d ∧ exact.microseconds ≠ d.microseconds ∧
      exact.normalized ≠ d.normalized)

structure Loss (a : Duration) (sub : Bool) (b d : Duration) : Prop where
  calculation : ∃ raw, Sum a sub b raw ∧ Saved raw d ∧ raw.microseconds ≠ d.microseconds
  changed : DurationTime.total a sub b ≠ d.normalized

theorem loss (ok : loses a sub b d = true) : Loss a sub b d := by
  cases eq : sum a sub b with
  | none => rw [loses,eq] at ok; cases ok
  | some raw =>
    rw [loses,eq,Option.any_some,decide_eq_true_eq] at ok
    have h := DurationTime.summed eq
    exact ⟨⟨_,h,Resolution.saved ok.1,ok.2.1⟩,h.exact ▸ ok.2.2⟩

theorem Loss.valid (h : Loss a sub b d) : d.valid = true := by
  obtain ⟨_,_,s,_⟩ := h.calculation
  exact s.output

theorem Loss.different (h : Loss a sub b d) {raw} (exact : Sum a sub b raw) : raw ≠ d := by
  intro eq
  exact h.changed (exact.exact.symm.trans (congrArg Duration.normalized eq))

structure Facts (sub : Bool) (diff next : Nat) (out : Int) (txt : Text) : Prop where
  first : Loss (single maximum) sub (single (orient sub (maximum - diff))) (single out)
  printed : BinaryDuration.Displays (single out) txt
  second : Loss (single out) sub (single next) (single out)
  precise : Captured out out

def valid (sub : Bool) (diff next : Nat) (out : Int) (txt : Text) :=
  loses (single maximum) sub (single (orient sub (maximum - diff))) (single out) &&
    (BinaryDuration.smallHead (single out) && decide (BinaryDuration.format (single out) = txt)) &&
    loses (single out) sub (single next) (single out) && decide (field out = some out)

theorem facts {diff next out txt} (ok : valid sub diff next out txt = true) :
    Facts sub diff next out txt := by
  rw [valid,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
  exact ⟨loss ok.1.1.1,BinaryDuration.displayed ok.1.1.2,loss ok.1.2,
    Resolution.captured (of_decide_eq_true ok.2)⟩

end JsProof.Objects.Temporal.DurationRoundedSum
