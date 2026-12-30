import Test262IntlTagOrderProgram
import ObjectIntlTagOrderRun
import ObjectIntlTagOrderEntries

/-!
Keep assertion order and the choice of result array or constructed object.
The disjunction is verified against one fresh singleton result. All negative
assertions have a grammar violation and a fresh range exception.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTagOrder
open Values Objects


open Intl.TagOrder (canonical rules ordinary ResultOf Entries)
open Intl.Locales (malformed text)

def fields (rows : Rows) : Enumerate.Fields :=
  rows.map fun pair => (pair.1,text pair.2)

def calls (repeated : Bool) (rows : Rows) : Rows :=
  if repeated then rows.flatMap fun pair => [(pair.2,pair.2), pair] else rows

def matchesRow (x : Text × Text) := decide (canonical rules x.1 = some x.2)

def alternative (s t : Text) : Bool :=
  match canonical rules s with
  | none => false
  | some actual => decide (actual = s ∨ actual = t)

def verify : Program → Bool
  | .either s t => alternative s t
  | .array fallback rows =>
    decide (rows.length = if fallback then 13 else 4) && rows.all matchesRow
  | .entries again rows bad =>
    decide (rows.length = if again then 11 else 8) &&
    decide (bad.length = if again then 6 else 0) &&
    ordinary (fields rows) && decide ((fields rows).length ≤ Arrays.maxLength) &&
    (calls again rows).all matchesRow && bad.all malformed

inductive Completed : Rows → Prop where
  | done : Completed []
  | tested : ResultOf rules s answer → Completed rest → Completed ((s,answer)::rest)

inductive Rejected : List Text → Prop where
  | done : Rejected []
  | tested : Intl.LocaleEntry.RangeFailure s → Rejected rest → Rejected (s::rest)

def Passed : Program → Prop
  | .either s t => ∃ answer, ResultOf rules s answer ∧ (answer = s ∨ answer = t)
  | .array fallback rows => rows.length = (if fallback then 13 else 4) ∧ Completed rows
  | .entries again rows bad =>
    rows.length = (if again then 11 else 8) ∧ bad.length = (if again then 6 else 0) ∧
    Entries (fields rows) ∧ Completed (calls again rows) ∧ Rejected bad

theorem completed {xs : Rows} (ok : xs.all matchesRow = true) : Completed xs := by
  induction xs with
  | nil => exact .done
  | cons pair rest ih =>
    obtain ⟨s,answer⟩ := pair
    rw [List.all_cons,Bool.and_eq_true,matchesRow,decide_eq_true_eq] at ok
    exact .tested (Intl.TagOrder.result ok.1) (ih ok.2)

theorem rejected {bad : List Text} (ok : bad.all malformed = true) : Rejected bad := by
  induction bad with
  | nil => exact .done
  | cons s rest ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .tested (Intl.LocaleEntry.rejected ok.1) (ih ok.2)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  cases p with
  | either s t =>
    rw [verify,alternative] at ok
    cases eq : canonical rules s with
    | none => rw [eq] at ok;cases ok
    | some answer =>
      rw [eq,decide_eq_true_eq] at ok
      exact ⟨answer,Intl.TagOrder.result eq,ok⟩
  | array fallback rows =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1,completed ok.2⟩
  | entries again rows bad =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨size1,size2⟩,named⟩,bound⟩,positive⟩,negative⟩ := ok
    exact ⟨size1,size2,Intl.TagOrder.entries named bound,completed positive,rejected negative⟩

end JsProof.Test262.IntlTagOrder
