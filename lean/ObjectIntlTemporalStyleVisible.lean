import ObjectIntlTemporalStyleDisplay

/-!
Each source predicate is literal substring membership. Absence of a
field in a recipe alone does not imply a missing substring. Decide the
actual searches on the selected strings, including full and short years.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TemporalStyle
open DatePlain (Shape)
open TemporalWall (included)
open Values (Text)

inductive Visible (value : Text) : List Hint → Prop
  | done : Visible value []
  | step {a : Hint} : included value a.needle = .flag a.present →
      Visible value rest → Visible value (a::rest)

def tests (value : Text) : List Hint → Bool
  | [] => true
  | a::xs => decide (TemporalWeekday.succeeds value a.needle = a.present) && tests value xs

theorem sound {value xs} (ok : tests value xs = true) : Visible value xs := by
  induction xs with
  | nil => exact .done
  | cons a rest ih =>
    rw [tests,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .step (congrArg Values.Datum.flag ok.1) (ih ok.2)

def ready (s r) := tests (display s r) (expectations s r)

theorem dateStyle (s d) : ready s (.date d) = true := by
  cases s <;> cases d <;> kernel_rfl

theorem timeStyle (s t) : ready s (.time t) = true := by
  cases s <;> cases t <;> kernel_rfl

end JsProof.Objects.Intl.TemporalStyle
