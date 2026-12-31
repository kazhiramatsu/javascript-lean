import Test262IntlHourCycle

set_option Elab.async false
set_option backward.match.sparseCases false
open JsProof.Test262 JsProof.Objects
namespace HourCycleExamples
open Intl.HourCycle IntlHourCycle
open Intl.Options (ascii field)

example : locale (ascii "es") ⟨some .h23,some .h23,none⟩ = ascii "es-u-hc-h23" :=
  by kernel_rfl
example : locale (ascii "es") ⟨some .h23,some .h23,some false⟩ = ascii "es" :=
  by kernel_rfl
example : select ⟨none,none,some true⟩ = ⟨none,false⟩ := modified ..
example (d : Data) : (cycle d ⟨some .h12,some .h11,some false⟩).short = false := d.late
example (d : Data) : visible d ⟨some .h12,some .h11,some false⟩ false = none := rfl
example : (fields (ascii "x") none).own (field "hour12") = none := by kernel_rfl
example : (fields (ascii "x") (some .h24)).own (field "hour12") =
    some (.fresh (.primitive (.flag false))) := by kernel_rfl
example : quantity (.style true .medium) = 14 := by kernel_rfl
example : quantity (.style false .full) = 0 := by kernel_rfl
example : Rejected sample names 23 := firstFailure
example : ¬Matches ja (sample ja) := by
  intro h
  have bad : Code.h12 = .h11 := h.2
  cases bad
example : Matches ja (alternate ja) := other ja
example : verify .defaultData .numeric = false := by kernel_rfl
example : parse [] = none := by kernel_rfl

end HourCycleExamples

#print axioms JsProof.Test262.IntlHourCycle.passBoth
#print axioms JsProof.Test262.IntlHourCycle.verified
#print axioms JsProof.Objects.Intl.HourCycle.firstFailure
#print axioms JsProof.Objects.Intl.HourCycle.exactCondition
#print axioms JsProof.Objects.Intl.HourCycle.other
