import ObjectDateCanonical

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

namespace JsProof.Objects.Dates.Canonical.Examples
open Temporal.Options (ascii)

theorem no_negative_zero : parse (ascii "-000000-01-01T01:01Z") = none := by rfl
theorem no_heuristic : parse (ascii "31 Dec 2019") = none := by rfl
theorem no_normalization : parse (ascii "2018-01-01T23:59:60Z") = none := by rfl
theorem bad_calendar : parse (ascii "1900-02-29T12:30Z") = none := by rfl
theorem leap : Parsed (ascii "2000-02-29T00:00Z") (.finite 951782400000) := parsed rfl
theorem outside : Parsed (ascii "+275761-03-12T12:30Z") .invalid := parsed rfl

#print axioms JsProof.Objects.Dates.Canonical.Examples.no_negative_zero
#print axioms JsProof.Objects.Dates.Canonical.Examples.no_heuristic
#print axioms JsProof.Objects.Dates.Canonical.Examples.no_normalization
#print axioms JsProof.Objects.Dates.Canonical.Examples.bad_calendar
#print axioms JsProof.Objects.Dates.Canonical.Examples.leap
#print axioms JsProof.Objects.Dates.Canonical.Examples.outside

end JsProof.Objects.Dates.Canonical.Examples
