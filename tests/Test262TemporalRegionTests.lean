import Test262Reflexivity
import Test262TemporalRegion

set_option backward.match.sparseCases false
set_option maxHeartbeats 3500000
set_option maxRecDepth 21000
namespace JsProof.Test262.TemporalRegion.Controls
open Objects.Temporal
open GeneratorMeta (ascii)

def resolve (x : String) := Region.parse (ascii x)
theorem folded : resolve "aMeRiCa/lOs_aNgElEs" = some (ascii "America/Los_Angeles") := by kernel_rfl
theorem alias : resolve "ASIA/CALCUTTA" = some (ascii "Asia/Calcutta") := by kernel_rfl
theorem afterZulu :
    resolve "2001-01-02T13:01Z[America/Los_Angeles]" = some (ascii "America/Los_Angeles") :=
  by kernel_rfl
theorem priority :
    resolve "2002-03-04T12:00+03:00[America/Vancouver]" = some (ascii "America/Vancouver") :=
  by kernel_rfl
theorem twoNames : resolve "2024-01-02T03:04[Asia/Tokyo][America/New_York]" = none := by kernel_rfl
theorem unrecognized : test .plainDateTime .raises (ascii "America/Atlantis") = false := by kernel_rfl
theorem missingName : test .plainDateTime .raises (ascii "2002-03-04T11:00") = true := by kernel_rfl
theorem borrowedZone : test .zonedDateTime (.observed "zdt" (.literal (ascii "America/Vancouver")))
    (ascii "America/New_York") = false := by kernel_rfl
theorem notInstant : blocks [⟨.standalone,[ascii "Europe/Berlin"],.instant,.normal⟩] = false :=
  by kernel_rfl
end JsProof.Test262.TemporalRegion.Controls

#print axioms JsProof.Objects.Temporal.Region.found
#print axioms JsProof.Objects.Temporal.Region.resolved
#print axioms JsProof.Objects.Temporal.Region.facts
#print axioms JsProof.Objects.Temporal.Region.local_exact
#print axioms JsProof.Objects.Temporal.Region.zoned_independent
#print axioms JsProof.Objects.Temporal.Region.exampleClock
#print axioms JsProof.Test262.TemporalRegion.frame
#print axioms JsProof.Test262.TemporalRegion.run
#print axioms JsProof.Test262.TemporalRegion.make
#print axioms JsProof.Test262.TemporalRegion.accessor
#print axioms JsProof.Test262.TemporalRegion.shape
#print axioms JsProof.Test262.TemporalRegion.effect
#print axioms JsProof.Test262.TemporalRegion.execute
#print axioms JsProof.Test262.TemporalRegion.ran
#print axioms JsProof.Test262.TemporalRegion.realized
#print axioms JsProof.Test262.TemporalRegion.Direct.verified
#print axioms JsProof.Test262.TemporalRegion.Direct.realized
#print axioms JsProof.Test262.TemporalRegion.lexAll
#print axioms JsProof.Test262.TemporalRegion.parse
#print axioms JsProof.Test262.TemporalRegion.verified
#print axioms JsProof.Test262.TemporalRegion.pass
#print axioms JsProof.Test262.TemporalRegion.Controls.folded
#print axioms JsProof.Test262.TemporalRegion.Controls.alias
#print axioms JsProof.Test262.TemporalRegion.Controls.afterZulu
#print axioms JsProof.Test262.TemporalRegion.Controls.priority
#print axioms JsProof.Test262.TemporalRegion.Controls.twoNames
#print axioms JsProof.Test262.TemporalRegion.Controls.unrecognized
#print axioms JsProof.Test262.TemporalRegion.Controls.missingName
#print axioms JsProof.Test262.TemporalRegion.Controls.borrowedZone
#print axioms JsProof.Test262.TemporalRegion.Controls.notInstant
