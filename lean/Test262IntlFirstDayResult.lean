import Test262IntlFirstDayTable
import ObjectIntlWeekday

/-!
Check all calendar data sets. The ordinal assertion is
independent of the implementation-defined weekend. The other two
observations read the slot and the complete canonicalized identifier.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFirstDay
open Values Objects


open Intl.Weekday
open Intl.Info (Week Day WeekResult week_result)
open Intl.Options (field)
open ArrayCallback (indexValue)

def agrees (f : Form) (s : Text) (want : Expected) : Bool :=
  if f.useWeek then
    match day s with
    | none => false
    | some d => decide (want = .ordinal d.ordinal)
  else decide (want = .text (if f = .rendered then stringify s else s))

structure Returns (s : Text) (expected : Expected) : Prop where
  ordinal : ∀ w : Week, expected = .ordinal (choose w s).firstDay.ordinal
  object : ∀ {S : Type} (h : Heap S) p a w, WeekResult h p a (choose w s)
  field : ∀ (p i : ObjectId) w, (Intl.Info.weekObject p i (choose w s)).own (field "firstDay") =
    some (.fresh (.primitive expected.datum))
  weekend : ∀ w : Week, (choose w s).weekend = w.weekend

def Observed (f : Form) (s : Text) (want : Expected) :=
  if f.useWeek then Returns s want
  else want = .text (if f = .rendered then stringify s else s)

theorem result {f : Form} {s : Text} {want : Expected} (ok : agrees f s want = true) :
    Observed f s want := by
  unfold agrees Observed at *
  split at ok
  next reads =>
    rw [ite_eq_left reads]
    cases found : day s with
    | none => rw [found] at ok; cases ok
    | some d =>
      rw [found] at ok
      have eq : want = .ordinal d.ordinal := of_decide_eq_true ok
      subst want
      refine ⟨?_,fun h p a w => week_result h p a _,?_,fun w => (override found w).2⟩
      · intro w
        rw [(override found w).1]
      · intro p i w
        rw [(week_result (⟨[],()⟩ : Heap Unit) p 0 (choose w s)).first,
          (override found w).1]
        rfl
  next reads =>
    rw [ite_eq_right reads]
    exact of_decide_eq_true ok

end JsProof.Test262.IntlFirstDay
