import Test262IntlDateZoneRead
import ObjectIntlDateZoneResult
import Test262IntlDisplayRealm

/-!
Verify every entry. The table uses the actual Object.keys order and the values fetched via the keys. The array uses the conditional suffix projected from length.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateZone
open Values Objects


open Intl.DateZone
open Intl.NumericAbrupt (Every)

def Program.checked : Program → Bool
  | .basic xs => decide (xs ≠ []) && xs.all (fun s => valid (Intl.DateZone.basic s))
  | .table xs => decide (xs ≠ []) && legal xs && xs.all valid

def verify (p : Program) := IntlDisplay.available .dateTime && p.checked

inductive Ran : Program → Prop where
  | basic : xs ≠ [] → Every Short xs → Ran (.basic xs)
  | table : xs ≠ [] → Extracted xs → Every Answer xs → Ran (.table xs)

theorem checked {α : Type} {P : α → Prop} {f : α → Bool} {xs}
    (ok : List.all xs f = true) (each : ∀ {i}, f i = true → P i) : Every P xs := by
  induction xs with
  | nil => exact .done
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact .next (each ok.1) (ih ok.2)

structure Passed (p : Program) : Prop where
  constructorSlot : IntlDisplay.Instance .dateTime
  result : Ran p

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true] at ok
  refine ⟨IntlDisplay.instanceOf ok.1,?_⟩
  have run := ok.2
  cases p with
  | basic xs =>
    rw [Program.checked,Bool.and_eq_true,decide_eq_true_eq] at run
    exact .basic run.1 (checked run.2 short)
  | table xs =>
    rw [Program.checked,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at run
    exact .table run.1.1 (extracted run.1.2) (checked run.2 answer)
end JsProof.Test262.IntlDateZone
