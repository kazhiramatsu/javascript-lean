import Test262Reflexivity
import ObjectIntlTestStringHarness
import ObjectStringCase
import Test262NumberTextWitness

/-!
The invalid option list uses a case change selected from the first
sample. Check that branch using the shared Unicode casing semantics and
validate the minus-one spelling with the binary64 text witness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTestString
open Values Objects


open Intl.TestString
open Intl.Options (ascii)
set_option exponentiation.threshold 4096

def upper : Site → Text
  | .locale _ => ascii "LOOKUP"
  | .usage => ascii "SORT"
  | .sensitivity => ascii "BASE"
  | .formatMatcher => ascii "BASIC"
  | .currencyDisplay _ => ascii "CODE"
  | .priority => ascii "AUTO"
  | .style => ascii "DECIMAL"

def Changes (k : Site) :=
  Strings.Casing.Transformed .upper (ascii k.first) (upper k) ∧
  upper k ≠ ascii k.first

theorem changes (k : Site) : Changes k := by
  constructor
  · apply Strings.Casing.transform_iff.mp
    cases k <;> simp only [upper, Site.first] <;> kernel_rfl
  · cases k <;> simp only [upper, Site.first] <;> decide

theorem minusOne :
    NumberText.render (.ofInt (-1)) = some (ascii "-1") ∧
    NumericText.toNumber (ascii "-1") = some (.ofInt (-1)) := by
  have rendered := NumberText.Witness.rendered
    (show NumberText.Witness.accepts (.ofInt (-1)) (ascii "-1") = true from by kernel_rfl)
  exact ⟨rendered,(NumberText.render_iff.mp rendered).2⟩

theorem methodMiss (k : Site) :
    k.extra = true → ascii k.first ≠ ascii "any" ∧ ascii k.first ≠ ascii "currency" := by
  intro _
  cases k <;> simp only [Site.first] <;> decide

end JsProof.Test262.IntlTestString
