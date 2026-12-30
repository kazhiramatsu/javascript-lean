import ObjectTemporalStepRoundTime

/-!
The scaled step must be positive. Balance a fixed duration with the
original largest day or hour, prove exact recombination and check the
result's representable limits before allocating it.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.StepRound
open Values (Number Text)
open Options (Measure Group)
open Rounding (Mode step step_pos)
open Precision (Settings)
open Assign (bind_some_iff)

open Rounding (signed checkedClock balanced)
variable {s : Settings} {offset k : Int} {p v : Payload}

theorem computed (pos : 0 < k) (ok : compute s offset k p = some v) :
    Rounded s offset k p v := by
  cases p <;> rw [compute] at ok
  case instant =>
    cases ok
    exact .instant ((Rounding.rounded_iff pos).mp rfl)
  case zonedUTC =>
    obtain ⟨x,read,ok⟩ := bind_some_iff.mp ok
    cases ok
    exact .zone rfl (local_result pos read)
  case time =>
    obtain ⟨x,read,rest⟩ := bind_some_iff.mp ok
    obtain ⟨_,clock,done⟩ := bind_some_iff.mp rest
    cases done
    exact .time (local_result pos read) (balanced clock)
  case dateTime =>
    obtain ⟨x,read,rest⟩ := bind_some_iff.mp ok
    obtain ⟨_,d,rest⟩ := bind_some_iff.mp rest
    obtain ⟨_,clock,done⟩ := bind_some_iff.mp rest
    cases done
    exact .dateTime (local_result pos read) d (balanced clock)
  case duration d =>
    obtain ⟨_,check,done⟩ := bind_some_iff.mp ok
    have spec : (DurationTime.fixed d && decide (DurationTime.largest d ≤ 1)) = true := by
      cases h : DurationTime.fixed d && decide (DurationTime.largest d ≤ 1) with
      | true => rfl
      | false => rw [h] at check; cases check
    cases done
    obtain ⟨fixed,largest⟩ := Bool.and_eq_true_iff.mp spec
    refine .duration fixed (of_decide_eq_true largest) ?_ ?_
    · rw [DurationTime.balance_exact]
      exact (Rounding.signed_iff pos).mp rfl
    · rw [DurationTime.balance_exact]
  all_goals cases ok

def calculate (a : Fields) (offset : Int) (p : Payload) : Option Payload := do
  let s ← read p.family a
  let k ← step s.unit
  let v ← compute s offset (k * s.increment) p
  guard v.valid
  return v

structure Result (a : Fields) (offset : Int) (p v : Payload) : Prop where
  accepted : ∃ s k, Valid p.family a s ∧ step s.unit = some k ∧
    Rounded s offset (k * s.increment) p v
  valid : v.valid = true
  family : v.family = p.family

theorem calculated {a} (ok : calculate a offset p = some v) : Result a offset p v := by
  obtain ⟨s,read,rest⟩ := bind_some_iff.mp ok
  obtain ⟨k,length,rest⟩ := bind_some_iff.mp rest
  obtain ⟨x,done,rest⟩ := bind_some_iff.mp rest
  obtain ⟨_,test,last⟩ := bind_some_iff.mp rest
  cases last
  have good := valid read
  obtain ⟨_,eq,_,pos⟩ := good.scale
  cases Option.some.inj (eq.symm.trans length)
  have result := computed pos done
  refine ⟨⟨_,_,good,length,result⟩,?_,?_⟩
  · cases h : v.valid with
    | false => rw [h] at test; cases test
    | true => rfl
  · cases result <;> rfl

end JsProof.Objects.Temporal.StepRound
