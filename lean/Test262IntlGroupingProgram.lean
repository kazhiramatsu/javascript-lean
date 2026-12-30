import ObjectIntlGroupingRender
import Test262IntlSignNumber

/-!
Four integer powers and one intentionally shorter true-valued batch.
The selected path and site do not depend on expected output text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlGrouping
open Values Objects


open Intl.Grouping
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 4096

structure Received (a : Amount) : Prop where
  number : NumericText.toNumber a.text = some (.ofNat a.units)
  spelling : NumberText.spelling (.ofNat a.units) = a.text
  decimal : Intl.Round.Exact a.text a.decimal

theorem received (a : Amount) : Received a := by
  have check : NumberText.Witness.accepts (.ofNat a.units) a.text = true := by
    cases a <;> kernel_rfl
  have ok := NumberText.render_iff.mp (NumberText.Witness.rendered check)
  have regular : NumberText.canonical (.ofNat a.units) = .ofNat a.units := by
    cases a <;> kernel_rfl
  exact ⟨ok.2.trans (congrArg some regular),ok.1,exactInput a⟩

def sequence (extended : Bool) : List Setting :=
  if extended then [.always,.min2,.compact] else [.omitted,.enabled,.disabled]

def calls (p : Place) (x : Setting) : List Amount :=
  if p = .german ∧ x = .enabled then [.hundred,.thousand,.lakh]
  else [.hundred,.thousand,.myriad,.lakh]

structure Program where
  loc : Place
  extended : Bool
  answers : List Text
  deriving Repr, Lean.ToExpr

end JsProof.Test262.IntlGrouping
