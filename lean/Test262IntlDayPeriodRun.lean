import Test262IntlDayPeriodRead
import ObjectIntlDateAccess
import ObjectIntlDayPeriodParts

/-!
Both format and formatToParts follow from a stronger common certificate.
The host supplies a stable cycle of 24 English labels, the same for the
two option bags, an ordinary space, H12 Latin digits and a UTC local clock.
No observed boundaries are baked into the proof.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDayPeriod
open Values Objects


open Intl.DayPeriod
open Objects.Intl
open Intl.Options (ascii)
open ArrayJoin (item)

def primitive (s : String) := Value.primitive (.text (ascii s))
def options (w : Width) (numeric : Bool) : Digits.Access.Entries :=
  [("dayPeriod",primitive w.name)] ++ if numeric then [("hour",primitive "numeric")] else []

structure Initialized (w : Width) (numeric : Bool) : Prop where
  visits : DateAccess.Visited (options w numeric)
  assigned : Digits.Access.peek (Digits.Access.literal (options w numeric)) "dayPeriod" =
    primitive w.name
  legal : DateConflict.Field.period.rule.Valid (ascii w.name)
  hour : Digits.Access.peek (Digits.Access.literal (options w numeric)) "hour" =
    if numeric then primitive "numeric" else .undef
  allowed : numeric = true → DateConflict.Field.hour.rule.Valid (ascii "numeric")

theorem initialized (w : Width) (b : Bool) : Initialized w b := by
  refine ⟨DateAccess.visited _,?_,?_,?_,fun _ => ⟨"numeric",.head _,rfl⟩⟩
  · cases b <;> rfl
  · cases w with
    | long => exact ⟨"long",.tail _ (.tail _ (.head _)),rfl⟩
    | short => exact ⟨"short",.tail _ (.head _),rfl⟩
    | narrow => exact ⟨"narrow",.head _,rfl⟩
  · cases b <;> rfl

theorem present {xs : List Text} {i : Nat} (h : i < xs.length) :
    ∃ label, item xs i = some label := by
  induction xs generalizing i with
  | nil => exact False.elim (Nat.not_lt_zero _ h)
  | cons x xs ih =>
    cases i with
    | zero => exact ⟨x,rfl⟩
    | succ i => exact ih (Nat.lt_of_succ_lt_succ h)

def verify (p : Program) :=
  decide (p.labels = names p.width) && decide (p.numeric = p.width)

structure Passed (p : Program) : Prop where
  sameWidth : p.numeric = p.width
  primary : Initialized p.width false
  secondary : Initialized p.numeric true
  receivers : ∀ proto fn h, DateAccess.Received proto fn h
  allCycles : ∀ r : Durations, r.count = 24 →
    Chronology p.labels (timeline p.width r) (edges p.width) ∧
    ∀ i, i < 24 → ∃ label, item (timeline p.width r) i = some label ∧ Output i label

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  refine ⟨ok.2,initialized _ _,initialized _ _,DateAccess.received,?_⟩
  intro r good
  refine ⟨by rw [ok.1];exact chronological ..,?_⟩
  intro i valid
  obtain ⟨label,hit⟩ := present (xs:=timeline p.width r) (i:=i) (by
    rw [Intl.DayPeriod.length,good];exact valid)
  exact ⟨label,hit,everyHour good _ hit⟩

end JsProof.Test262.IntlDayPeriod
