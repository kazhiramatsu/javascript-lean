import Test262DateDisplayRealm
import Test262DateFields
import Test262Assert
import ObjectDateTimeClip

set_option backward.match.sparseCases false
namespace JsProof.Test262.DateDisplayInvalid
open Objects Objects.Dates DateDisplayRealm
open Values (Text)

structure Program where
  input : DateFields.Term
  method : Display.Style
  expected : Text
  deriving Lean.ToExpr

def check (p : Program) :=
  (DateFields.number p.input).any fun x =>
    decide (TimeClip.run x = .invalid) && decide (Display.invalid = p.expected)

def Verified (p : Program) :=
  ∃ x i w, DateFields.Numbered p.input x ∧ TimeClip.Clips x .invalid ∧
    DateRealm.Created realm initial .invalid i w ∧ Resolves w i p.method ∧
    (∀ tz, Display.Steps p.method tz w (.object i)
      (.normal (.primitive (.text Display.invalid)),w.heap)) ∧
    Harness.same (.text Display.invalid) (.text p.expected) = true

theorem verified {p} (ok : check p = true) : Verified p := by
  unfold check at ok
  cases fact : DateFields.number p.input with
  | none => rw [fact] at ok; cases ok
  | some n =>
    rw [fact] at ok
    change (decide (TimeClip.run n = .invalid) && decide (Display.invalid = p.expected)) = true at ok
    rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
    obtain ⟨_,_,made⟩ := DateRealm.create ready.base (e := .invalid) trivial
    exact ⟨n,_,_,DateFields.numbered fact,TimeClip.run_iff.mp ok.1,made,
      (ready.keep made.extendsOld).resolves made.holds _,Display.bad made.holds.slot _,
      (Harness.same_iff _ _).mpr (congrArg Values.Datum.text ok.2)⟩

end JsProof.Test262.DateDisplayInvalid
