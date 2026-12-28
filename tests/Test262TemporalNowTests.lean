import Test262Reflexivity
import Test262TemporalNow

set_option backward.match.sparseCases false
set_option maxHeartbeats 3600000
set_option maxRecDepth 14000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalNow.Controls
open Objects.Temporal.Now

def accepts (s : String) : Bool :=
  match lexAll s with
  | .ok ts => ((parse ts).map check).getD false
  | _ => false

theorem fresh : accepts
    "const sample = Temporal.Now.plainTimeISO(); assert(sample instanceof Temporal.PlainTime);" =
    true := by kernel_rfl

theorem wrong : accepts
    "const sample = Temporal.Now.plainTimeISO(); assert(sample instanceof Temporal.PlainDate);" =
    false := by kernel_rfl

theorem absent : accepts
    "const sample = Temporal.Now.instant(); assert.sameValue(sample.calendarId, 'iso8601');" =
    false := by kernel_rfl

theorem alias : accepts
    "const sample = Temporal.Now.instant(); assert(t instanceof Temporal.Instant);" =
    false := by kernel_rfl

theorem badTag : accepts
    "assert.sameValue(String(Temporal.Now), '[object Object]');" = false := by kernel_rfl

theorem undeclared : accepts
    "const sample = Temporal.Now.zonedDateTimeISO(); assert.sameValue(sample.timeZoneId, systemTimeZone);" =
    false := by kernel_rfl

theorem shifted : accepts
    "const sample = Temporal.Now.plainDateISO('Etc/GMT+7'); assert(sample instanceof Temporal.PlainDate);" =
    false := by kernel_rfl

theorem epochExists (k : Objects.Temporal.Now.Kind) : Nonempty (Sample k) := by
  cases k <;> first | exact ⟨epoch⟩ | exact ⟨epoch.toReading⟩

end JsProof.Test262.TemporalNow.Controls

#print axioms JsProof.Objects.Temporal.Now.facts
#print axioms JsProof.Objects.Temporal.Now.allocate
#print axioms JsProof.Objects.Temporal.Now.Obtained.member
#print axioms JsProof.Objects.Temporal.Now.distinct
#print axioms JsProof.Objects.Temporal.Now.ordered
#print axioms JsProof.Objects.Temporal.Now.frozen_negative
#print axioms JsProof.Objects.Temporal.Now.rewound
#print axioms JsProof.Test262.TemporalNow.Fixture.live
#print axioms JsProof.Test262.TemporalNow.Live.preserved
#print axioms JsProof.Test262.TemporalNow.field
#print axioms JsProof.Test262.TemporalNow.variables
#print axioms JsProof.Test262.TemporalNow.pair
#print axioms JsProof.Test262.TemporalNow.selected
#print axioms JsProof.Test262.TemporalNow.observe
#print axioms JsProof.Test262.TemporalNow.Display.ready
#print axioms JsProof.Test262.TemporalNow.Display.string
#print axioms JsProof.Test262.TemporalNow.called
#print axioms JsProof.Test262.TemporalNow.exercised
#print axioms JsProof.Test262.TemporalNow.different
#print axioms JsProof.Test262.TemporalNow.two
#print axioms JsProof.Test262.TemporalNow.verified
#print axioms JsProof.Test262.TemporalNow.pass
#print axioms JsProof.Test262.TemporalNow.Controls.fresh
#print axioms JsProof.Test262.TemporalNow.Controls.wrong
#print axioms JsProof.Test262.TemporalNow.Controls.absent
#print axioms JsProof.Test262.TemporalNow.Controls.alias
#print axioms JsProof.Test262.TemporalNow.Controls.badTag
#print axioms JsProof.Test262.TemporalNow.Controls.undeclared
#print axioms JsProof.Test262.TemporalNow.Controls.shifted
#print axioms JsProof.Test262.TemporalNow.Controls.epochExists
