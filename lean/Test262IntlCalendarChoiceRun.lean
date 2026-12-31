import Test262IntlCalendarChoiceRead

/-!
Collect both sides of the comparison. Table 1 alone does not
force the same ca data in every locale. In particular an extra
islamic-rgsa row can change the result under the same draft.
An islamic entry, on the other hand, is rewritten to islamic-tbla.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCalendarChoice
open Values (Text Number)
open Objects


open Intl.CalendarChoice
open Intl.Options (ascii)
inductive Lane
  | usual | helper | override | edition | extra
  deriving DecidableEq, Repr, Lean.ToExpr

def Program.lane : Program → Lane
  | .alias .. | .direct .. => .usual
  | .unavailable .. => .helper
  | .options .. => .override
  | .fallback => .edition
  | .ignored => .extra

def shape : Program → Bool
  | .alias _ _ _ bad _ _ _ => decide (bad = dotted)
  | .direct values aliases =>
      decide (values = Intl.Catalogue.Era.expected) &&
      decide (aliases = [(ascii "ethiopic-amete-alem",ascii "ethioaa"),
        (ascii "islamicc",ascii "islamic-civil")])
  | .unavailable xs => decide (xs = Intl.Catalogue.Era.expected)
  | .options rows => decide (rows.length = 4)
  | .fallback | .ignored => true

def verify (path : Lane) (p : Program) :=
  decide (p.lane = path) && shape p &&
  decide (run draft true {} p.plan = some (.passed p.size)) &&
  decide (run deployed false {} p.plan = some p.observed)

structure Passed (path : Lane) (p : Program) : Prop where
  profile : p.lane = path
  populated : shape p = true
  normative : Executes draft true {} p.plan (.passed p.size)
  observed : Executes deployed false {} p.plan p.observed

theorem verified {path p} (h : verify path p = true) : Passed path p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    decide_eq_true_eq,decide_eq_true_eq] at h
  exact ⟨h.1.1.1,h.1.1.2,executed h.1.2,executed h.2⟩

theorem recoded : Executes deployed true {} fallbackPlan (.passed 2) :=
  executed (by kernel_rfl)

theorem extraMatters : Executes deployed true {} rgsaPlan (.first 1 ⟨rgsa,[gregory],true⟩) :=
  executed (by kernel_rfl)

end JsProof.Test262.IntlCalendarChoice
