import Test262IntlTemporalLongDay

set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTemporalLongDay.Tests
open Objects
open Intl.TemporalLongDay
open Intl.Options (ascii)

example : Passed ⟨plain,checks,sequence⟩ := verified (by kernel_rfl)
example : verify ⟨plain,checks,[]⟩ = false := by kernel_rfl
example : verify ⟨plain,checks.tail,sequence⟩ = false := by kernel_rfl
example : verify ⟨instant,checks,sequence⟩ = false := by kernel_rfl
example : verify ⟨plain,checks,sequence.reverse⟩ = false := by kernel_rfl
example (z) (h : z ≠ 0) : ¬ Legacy z plain ms := fun x => h (hostRequired x)
example : clear (Intl.Digits.Access.literal [data "hour" "numeric"]) checks = false := by kernel_rfl
example : reading .instant ≠ reading .dateTime := differs.2
example (name : Nat → Values.Text) : name (index (reading .instant)) = name baseline :=
  dateMatch name _
end JsProof.Test262.IntlTemporalLongDay.Tests

#print axioms JsProof.Test262.IntlTemporalLongDay.passBoth
#print axioms JsProof.Test262.IntlTemporalLongDay.verified
#print axioms JsProof.Test262.IntlTemporalLongDay.complete
#print axioms JsProof.Test262.IntlTemporalLongDay.created
