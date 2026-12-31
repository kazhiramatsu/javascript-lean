import ObjectTemporalDurationTime
import ObjectTemporalResolutionSlots

/-!
Locate the first nonzero year, month or week on one of the operands. Such a pair is excluded by the fixed-time premise for either operation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.CalendarSum
open Values (Number Text)
open DurationTime (fixed sum Sum)
open Rounding (orient)
open Resolution (save Saved)
variable {a b c d : Duration} {sub : Bool}

def unit (d : Duration) : Option String :=
  if d.years ≠ 0 then some "years"
  else if d.months ≠ 0 then some "months"
  else if d.weeks ≠ 0 then some "weeks"
  else none

def reason (a b : Duration) : Option (Bool × String) :=
  match unit a,unit b with
  | some u,_ => some (true,u)
  | none,some u => some (false,u)
  | _,_ => none

theorem none_iff (d : Duration) : unit d = none ↔ fixed d = true := by
  simp only [unit,fixed,decide_eq_true_eq]
  split
  · next h => exact ⟨(by intro eq; cases eq),fun p => False.elim (h p.1)⟩
  · next hy =>
    split
    · next h => exact ⟨(by intro eq; cases eq),fun p => False.elim (h p.2.1)⟩
    · next hm =>
      split
      · next h => exact ⟨(by intro eq; cases eq),fun p => False.elim (h p.2.2)⟩
      · next hw => exact ⟨fun _ => ⟨Decidable.of_not_not hy,Decidable.of_not_not hm,Decidable.of_not_not hw⟩,fun _ => rfl⟩

structure Excluded (a b : Duration) (left : Bool) (name : String) : Prop where
  source : reason a b = some (left,name)
  which : if left then unit a = some name else unit a = none ∧ unit b = some name
  noTime : ∀ sub d, ¬ Sum a sub b d
  stops : ∀ sub, sum a sub b = none

theorem excluded {left name} (hit : reason a b = some (left,name)) :
    Excluded a b left name := by
  have noTime : ∀ sub d, ¬ Sum a sub b d := by
    intro sub d h
    rw [reason,(none_iff a).mpr h.timeLeft,(none_iff b).mpr h.timeRight] at hit
    cases hit
  refine ⟨hit,?_,noTime,?_⟩
  · unfold reason at hit
    cases ha : unit a with
    | some u => rw [ha] at hit; cases hit; rfl
    | none =>
      rw [ha] at hit
      cases hb : unit b with
      | none => rw [hb] at hit; cases hit
      | some u => rw [hb] at hit; cases hit; exact ⟨rfl,rfl⟩
  · intro sub
    cases eq : sum a sub b with
    | none => rfl
    | some d => exact False.elim (noTime sub d (DurationTime.summed eq))

end JsProof.Objects.Temporal.CalendarSum
