import Test262IntlCalendarChoice

set_option Elab.async false
set_option backward.match.sparseCases false

open JsProof.Test262 JsProof.Objects
namespace CalendarChoiceExamples
open IntlCalendarChoice Intl.CalendarChoice
open Intl.Options (ascii)

example : verify .edition .fallback = true := by kernel_rfl
example : verify .extra .ignored = true := by kernel_rfl
example : verify .usual .ignored = false := by kernel_rfl
example : verify .helper (.unavailable [gregory]) = false := by kernel_rfl
example : run deployed false {} (.compare (.same (.calendar 0) (.literal gregory) true)::[]) =
    none := by kernel_rfl

example : run draft true {} (aliasPlan (ascii "ISO8601") hebrew rgsa dotted
    (ascii "iso8601") (ascii "iso8601") gregory) = some (.passed 4) := by kernel_rfl

example : run draft true {} (aliasPlan (ascii "ISO8601") hebrew rgsa dotted
    (ascii "iso8601") hebrew gregory) = some (.first 1 ⟨ascii "iso8601",[hebrew],true⟩) :=
  by kernel_rfl
example : run deployed false {} (one (ascii "ethiopic-amete-alem") (ascii "ethioaa")) =
    some (.passed 1) := by kernel_rfl
example : resolve draft true ⟨some hebrew,some rgsa⟩ = ⟨tag hebrew,hebrew⟩ :=
  by kernel_rfl
example : resolve deployed true ⟨some hebrew,some rgsa⟩ = ⟨en,rgsa⟩ :=
  by kernel_rfl
example : resolve deployed true ⟨some islamic,none⟩ = ⟨tag islamic,tabular⟩ :=
  by kernel_rfl
example : extract (ascii "de-u-ca-gregory") = none := by kernel_rfl
example : extract (ascii "en-u-ca-hebrew") = some hebrew := by kernel_rfl
example : valid dotted = false := by kernel_rfl
example : parse [] = none := by kernel_rfl

end CalendarChoiceExamples

#print axioms JsProof.Test262.IntlCalendarChoice.passBoth
#print axioms JsProof.Test262.IntlCalendarChoice.verified
#print axioms JsProof.Test262.IntlCalendarChoice.alternative
#print axioms JsProof.Test262.IntlCalendarChoice.recoded
#print axioms JsProof.Test262.IntlCalendarChoice.extraMatters
#print axioms JsProof.Objects.Intl.CalendarChoice.executed
#print axioms JsProof.Objects.Intl.CalendarChoice.holds
