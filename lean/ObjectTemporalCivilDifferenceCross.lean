import ObjectTemporalCivilDifferenceContinue

/-!
Only the adjoining year can be needed for a one-month step. A jump
checks the direction and physical adjacency of the two years. The
caller additionally checks the new index and its month width.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Civil.Difference
open Shift (Amount Valid target Chosen sourceCode)
open Options (Measure)
open CalendarYear (Kind)
open Balance (Slot Moved Axis adjacent)

def cross (s : System) (back : Bool) (y : Int) (z : Year) (i : Int) : Option Slot := do
  if i < 0 then
    guard back
    let before ← s.plan (y-1)
    guard (decide (before.start + (before.widths.sum : Int) = z.start))
    return ⟨y-1,before,i + Axis.months.span before⟩
  else if Axis.months.span z ≤ i then
    guard (!back)
    let after ← s.plan (y+1)
    guard (decide (z.start + (z.widths.sum : Int) = after.start))
    return ⟨y+1,after,i - Axis.months.span z⟩
  else return ⟨y,z,i⟩

variable {s : System} {back : Bool} {x : Slot} {y i : Int} {z : Year}

theorem crossed (p : s.plan y = some z) (ok : cross s back y z i = some x) :
    s.plan x.year = some x.plan ∧ Future s back y i x := by
  unfold cross at ok
  split at ok
  · next low =>
    obtain ⟨_,b,ok⟩ := Shift.unpack ok
    have eq := Shift.requireTrue b
    obtain ⟨u,h,ok⟩ := Shift.unpack ok
    obtain ⟨_,touch,ok⟩ := Shift.unpack ok
    have close := of_decide_eq_true (Shift.requireTrue touch)
    cases ok
    subst back
    exact ⟨h,earlier p low h close⟩
  · next low =>
    split at ok
    · next high =>
      obtain ⟨_,b,ok⟩ := Shift.unpack ok
      have eq := Shift.requireTrue b
      have right : back = false := by cases back <;> first | rfl | contradiction
      obtain ⟨u,h,ok⟩ := Shift.unpack ok
      obtain ⟨_,touch,ok⟩ := Shift.unpack ok
      have close := of_decide_eq_true (Shift.requireTrue touch)
      cases ok
      subst back
      exact ⟨h,later p (Int.not_lt.mp low) high h close⟩
    · cases ok;exact ⟨p,sameYear s back y i z⟩

end JsProof.Objects.Temporal.Civil.Difference
