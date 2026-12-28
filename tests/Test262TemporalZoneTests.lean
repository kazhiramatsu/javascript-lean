import Test262Reflexivity
import Test262TemporalZone

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 26000
namespace JsProof.Test262.TemporalZone.Controls
open Objects.Temporal.ZoneString (Verdict Fault)
open GeneratorMeta (ascii)

def zone (s : String) := Objects.Temporal.ZoneString.parse (ascii s)

theorem marked : zone "2000-02-29T03:00:00+01:00[-02:12]" =
    some (.valid (some (-132))) := by kernel_rfl
theorem zulu : zone "2001-03-04T1730Z" = some (.valid none) := by kernel_rfl
theorem mixed : zone "uTC" = some (.valid none) := by kernel_rfl
theorem negative : zone "-000000-01-02T11:00Z" = some (.invalid .minusZero) := by kernel_rfl
theorem missing : zone "2000-02-29T12:34" = some (.invalid .missing) := by kernel_rfl
theorem leap : zone "2000-12-31T23:59:60Z[UTC]" = some (.valid none) := by kernel_rfl
theorem badLeap : zone "2000-12-31T23:59Z[+01:02:60]" = some (.invalid .subminute) := by kernel_rfl
theorem fractional : zone "2000-12-31T23:59+01:02:00.000000000" =
    some (.invalid .subminute) := by kernel_rfl
theorem secondsAndName : zone "2000-12-31T23:59+01:02:03[UTC]" =
    some (.valid none) := by kernel_rfl
theorem noGuess : zone "Europe/Paris" = none := by kernel_rfl
theorem noThrow : test .plainTime .raises (ascii "Europe/Paris") = false := by kernel_rfl
theorem noMatch : test .zonedDateTime (.observed "sample" .current)
    (ascii "-0130") = false := by kernel_rfl
theorem different : test .zonedDateTime (.observed "sample" (.literal (ascii "UTC")))
    (ascii "+00:00") = false := by kernel_rfl

end JsProof.Test262.TemporalZone.Controls

#print axioms JsProof.Objects.Temporal.ZoneString.annotated
#print axioms JsProof.Objects.Temporal.ZoneString.zero_is_not_utc
#print axioms JsProof.Objects.Temporal.ZoneString.valid_identifier
#print axioms JsProof.Objects.Temporal.ZoneString.selected
#print axioms JsProof.Objects.Temporal.ZoneString.accepted
#print axioms JsProof.Objects.Temporal.ZoneString.subminute_zero
#print axioms JsProof.Objects.Temporal.ZoneString.compact_ok
#print axioms JsProof.Objects.Temporal.ZoneString.facts
#print axioms JsProof.Objects.Temporal.ZoneString.in_range
#print axioms JsProof.Objects.Temporal.ZoneString.clockExists
#print axioms JsProof.Test262.TemporalZone.Fixture.live
#print axioms JsProof.Test262.TemporalZone.Live.later
#print axioms JsProof.Test262.TemporalZone.exception
#print axioms JsProof.Test262.TemporalZone.frame
#print axioms JsProof.Test262.TemporalZone.prior
#print axioms JsProof.Test262.TemporalZone.success
#print axioms JsProof.Test262.TemporalZone.accessor
#print axioms JsProof.Test262.TemporalZone.effect
#print axioms JsProof.Test262.TemporalZone.execute
#print axioms JsProof.Test262.TemporalZone.verified
#print axioms JsProof.Test262.TemporalZone.realized
#print axioms JsProof.Test262.TemporalZone.pass
#print axioms JsProof.Test262.TemporalZone.Controls.marked
#print axioms JsProof.Test262.TemporalZone.Controls.zulu
#print axioms JsProof.Test262.TemporalZone.Controls.mixed
#print axioms JsProof.Test262.TemporalZone.Controls.negative
#print axioms JsProof.Test262.TemporalZone.Controls.missing
#print axioms JsProof.Test262.TemporalZone.Controls.leap
#print axioms JsProof.Test262.TemporalZone.Controls.badLeap
#print axioms JsProof.Test262.TemporalZone.Controls.fractional
#print axioms JsProof.Test262.TemporalZone.Controls.secondsAndName
#print axioms JsProof.Test262.TemporalZone.Controls.noGuess
#print axioms JsProof.Test262.TemporalZone.Controls.noThrow
#print axioms JsProof.Test262.TemporalZone.Controls.noMatch
#print axioms JsProof.Test262.TemporalZone.Controls.different
