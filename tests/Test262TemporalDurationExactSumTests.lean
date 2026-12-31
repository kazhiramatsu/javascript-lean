import Test262TemporalDurationExactSum
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalDurationExactSum.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "let duration1=Temporal.Duration.from({microseconds:8,nanoseconds:0});let duration2=Temporal.Duration.from({microseconds:7,nanoseconds:1000});TemporalHelpers.assertDuration(duration1.add(duration2),0,0,0,0,0,0,0,0,16,0,\"duration1.add(duration2)\");" = true := by kernel_rfl
example : accepts "const duration1=Temporal.Duration.from({microseconds:Number.MAX_SAFE_INTEGER+1,nanoseconds:0});const duration2=Temporal.Duration.from({microseconds:-3,nanoseconds:-1000});TemporalHelpers.assertDuration(duration1.subtract(duration2),0,0,0,0,0,0,0,0,9007199254740996,0,\"duration1.subtract(duration2)\");" = true := by kernel_rfl
example : accepts "const duration1=Temporal.Duration.from({seconds:86_440,nanoseconds:11});const duration2=Temporal.Duration.from({seconds:-86440+86400,nanoseconds:-11,days:-1});const nanos=86440_000_000_011n*2n;TemporalHelpers.assertDuration(duration1.subtract(duration2),0,0,0,Number((nanos/(24n*60n*60n*1_000_000_000n))),Number((nanos/(60n*60n*1000000000n))%24n),Number((nanos/(60n*1000000000n))%60n),Number((nanos/1000000000n)%60n),Number((nanos/1000000n)%1000n),Number((nanos/1000n)%1000n),Number(nanos%1000n),\"duration1.subtract(duration2)\");" = true := by kernel_rfl
example : accepts "const duration1=Temporal.Duration.from({nanoseconds:Number.MAX_SAFE_INTEGER});const duration2=Temporal.Duration.from({nanoseconds:3,days:1});const nanos=BigInt(Number.MAX_SAFE_INTEGER)+3n;TemporalHelpers.assertDuration(duration1.add(duration2),0,0,0,1+Number((nanos/(24n*60n*60n*1_000_000_000n))),Number((nanos/(60n*60n*1000000000n))%24n),Number((nanos/(60n*1000000000n))%60n),Number((nanos/1000000000n)%60n),Number((nanos/1000000n)%1000n),Number((nanos/1000n)%1000n),Number(nanos%1000n),\"duration1.add(duration2)\");" = true := by kernel_rfl
example : accepts "let duration1=Temporal.Duration.from({microseconds:8,nanoseconds:0});let duration2=Temporal.Duration.from({microseconds:7,nanoseconds:1000});TemporalHelpers.assertDuration(duration1.add(duration2),0,0,0,0,0,0,0,0,15,0,\"duration1.add(duration2)\");" = false := by kernel_rfl
example : accepts "let duration1=Temporal.Duration.from({microseconds:8,nanoseconds:0});let duration2=Temporal.Duration.from({microseconds:7,nanoseconds:1000});TemporalHelpers.assertDuration(duration1.add(duration2),0,0,0,0,0,0,0,0,16,0,\"duration1.add(duration2)\");0;" = false := by kernel_rfl
example : accepts "let duration1=Temporal.Duration.from({microseconds:8,nanoseconds:0});let duration2=Temporal.Duration.from({microseconds:7,nanoseconds:1000});TemporalHelpers.assertDuration(duration1.subtract(duration2),0,0,0,0,0,0,0,0,16,0,\"duration1.add(duration2)\");" = false := by kernel_rfl
example : accepts "const duration1=Temporal.Duration.from({microseconds:Number.MAX_SAFE_INTEGER+1,nanoseconds:0});const duration2=Temporal.Duration.from({microseconds:-3,nanoseconds:-1000});TemporalHelpers.assertDuration(duration1.subtract(duration2),0,0,0,0,0,0,0,0,9007199254740995,0,\"duration1.subtract(duration2)\");" = false := by kernel_rfl
example : accepts "const duration1=Temporal.Duration.from({microseconds:Number.MAX_SAFE_INTEGER+1,nanoseconds:0});const duration2=Temporal.Duration.from({microseconds:-3,nanoseconds:1000});TemporalHelpers.assertDuration(duration1.subtract(duration2),0,0,0,0,0,0,0,0,9007199254740996,0,\"duration1.subtract(duration2)\");" = false := by kernel_rfl
example : accepts "const duration1=Temporal.Duration.from({seconds:86_440,nanoseconds:11});const duration2=Temporal.Duration.from({seconds:-86440+86400,nanoseconds:-11,days:-1});const nanos=86440_000_000_012n*2n;TemporalHelpers.assertDuration(duration1.subtract(duration2),0,0,0,Number((nanos/(24n*60n*60n*1_000_000_000n))),Number((nanos/(60n*60n*1000000000n))%24n),Number((nanos/(60n*1000000000n))%60n),Number((nanos/1000000000n)%60n),Number((nanos/1000000n)%1000n),Number((nanos/1000n)%1000n),Number(nanos%1000n),\"duration1.subtract(duration2)\");" = false := by kernel_rfl
example : accepts "const duration1=Temporal.Duration.from({seconds:86_440,nanoseconds:11});const duration2=Temporal.Duration.from({seconds:-86440+86400,nanoseconds:-11,days:-1});const nanos=86440_000_000_011n*2n;TemporalHelpers.assertDuration(duration1.subtract(duration2),0,0,0,Number((nanos/(23n*60n*60n*1_000_000_000n))),Number((nanos/(60n*60n*1000000000n))%24n),Number((nanos/(60n*1000000000n))%60n),Number((nanos/1000000000n)%60n),Number((nanos/1000000n)%1000n),Number((nanos/1000n)%1000n),Number(nanos%1000n),\"duration1.subtract(duration2)\");" = false := by kernel_rfl
example : accepts "const duration1=Temporal.Duration.from({nanoseconds:Number.MAX_SAFE_INTEGER});const duration2=Temporal.Duration.from({nanoseconds:3,days:1});const nanos=BigInt(Number.MAX_SAFE_INTEGER)+3n;TemporalHelpers.assertDuration(duration1.add(duration2),0,0,0,Number((nanos/(24n*60n*60n*1_000_000_000n))),Number((nanos/(60n*60n*1000000000n))%24n),Number((nanos/(60n*1000000000n))%60n),Number((nanos/1000000000n)%60n),Number((nanos/1000000n)%1000n),Number((nanos/1000n)%1000n),Number(nanos%1000n),\"duration1.add(duration2)\");" = false := by kernel_rfl
example : accepts "const duration1=Temporal.Duration.from({nanoseconds:Number.MAX_SAFE_INTEGER});const duration2=Temporal.Duration.from({nanoseconds:3,days:1});const nanos=BigInt(Number.MAX_SAFE_INTEGER)+3;TemporalHelpers.assertDuration(duration1.add(duration2),0,0,0,1+Number((nanos/(24n*60n*60n*1_000_000_000n))),Number((nanos/(60n*60n*1000000000n))%24n),Number((nanos/(60n*1000000000n))%60n),Number((nanos/1000000000n)%60n),Number((nanos/1000000n)%1000n),Number((nanos/1000n)%1000n),Number(nanos%1000n),\"duration1.add(duration2)\");" = false := by kernel_rfl
example : accepts "const duration1=Temporal.Duration.from({nanoseconds:Number.MAX_SAFE_INTEGER});const duration2=Temporal.Duration.from({nanoseconds:3,days:1});const nanos=BigInt(Number.MAX_SAFE_INTEGER)+3n;TemporalHelpers.assertDuration(duration1.add(duration2),0,0,0,1+Number((nanos/(24n*60n*60n*1_000_000_000n))),Number((nanos/(60n*60n*1000000000n))%24n),Number((nanos/(60n*1000000000n))%60n),Number((nanos/1000000000n)%60n),Number((nanos/1000000n)%999n),Number((nanos/1000n)%1000n),Number(nanos%1000n),\"duration1.add(duration2)\");" = false := by kernel_rfl

end JsProof.Test262.TemporalDurationExactSum.Examples

#print axioms JsProof.Test262.TemporalDurationExactSum.exactInt
#print axioms JsProof.Test262.TemporalDurationExactSum.evaluated
#print axioms JsProof.Test262.TemporalDurationExactSum.checkedEntry
#print axioms JsProof.Test262.TemporalDurationExactSum.usableFields
#print axioms JsProof.Test262.TemporalDurationExactSum.computes
#print axioms JsProof.Test262.TemporalDurationExactSum.products
#print axioms JsProof.Test262.TemporalDurationExactSum.divisions
#print axioms JsProof.Test262.TemporalDurationExactSum.reference
#print axioms JsProof.Test262.TemporalDurationExactSum.literalExact
#print axioms JsProof.Test262.TemporalDurationExactSum.compared
#print axioms JsProof.Test262.TemporalDurationExactSum.create
#print axioms JsProof.Test262.TemporalDurationExactSum.prepare
#print axioms JsProof.Test262.TemporalDurationExactSum.accepted
#print axioms JsProof.Test262.TemporalDurationExactSum.Answer.exact
#print axioms JsProof.Test262.TemporalDurationExactSum.fresh
#print axioms JsProof.Test262.TemporalDurationExactSum.call
#print axioms JsProof.Test262.TemporalDurationExactSum.verified
#print axioms JsProof.Test262.TemporalDurationExactSum.realized



#print axioms JsProof.Test262.TemporalDurationExactSum.prove
