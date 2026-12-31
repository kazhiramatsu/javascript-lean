import Test262TemporalDurationExcess
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalDurationExcess.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "var duration=Temporal.Duration.from({days:76_000_000_000});assert.throws(RangeError,()=>duration.add(duration));" = true := by kernel_rfl
example : accepts "var duration1=Temporal.Duration.from({days:81000000000});var duration2=Temporal.Duration.from({days:-63000000000});assert.throws(RangeError,()=>duration1.subtract(duration2));" = true := by kernel_rfl
example : accepts "var one=Temporal.Duration.from({nanoseconds:-9.0071992547409909e+24});var two=Temporal.Duration.from({microseconds:92_0000});assert.throws(RangeError,()=>one.subtract(two));" = true := by kernel_rfl
example : accepts "var one=Temporal.Duration.from({nanoseconds:9.0071992547409909e+24});var two=Temporal.Duration.from({microseconds:92_0000});assert.throws(RangeError,()=>one.add(two));" = true := by kernel_rfl
example : accepts "const maxSec=Number.MAX_SAFE_INTEGER;\nconst maxMs=6_200_000_000_000_000_000;\nconst maxUs=6100000000000000000000;\nconst maxNs=6200000000000000000000000;\nconst durations=[Temporal.Duration.from({seconds:maxSec}),Temporal.Duration.from({milliseconds:maxMs}),Temporal.Duration.from({microseconds:maxUs}),Temporal.Duration.from({nanoseconds:maxNs}),Temporal.Duration.from({seconds:-maxSec}),Temporal.Duration.from({milliseconds:-maxMs}),Temporal.Duration.from({microseconds:-maxUs}),Temporal.Duration.from({nanoseconds:-maxNs}),]\nfor(let duration of durations){assert.throws(RangeError,()=>{duration.add(duration);});}" = true := by kernel_rfl
example : accepts "const maxSec=Number.MAX_SAFE_INTEGER;\nconst maxMs=6_200_000_000_000_000_000;\nconst maxUs=6100000000000000000000;\nconst maxNs=6200000000000000000000000;\nconst durations=[Temporal.Duration.from({seconds:maxSec}),Temporal.Duration.from({milliseconds:maxMs}),Temporal.Duration.from({microseconds:maxUs}),Temporal.Duration.from({nanoseconds:maxNs}),Temporal.Duration.from({seconds:-maxSec}),Temporal.Duration.from({milliseconds:-maxMs}),Temporal.Duration.from({microseconds:-maxUs}),Temporal.Duration.from({nanoseconds:-maxNs}),];\nfor(let duration of durations){assert.throws(RangeError,()=>{duration.subtract(duration.negated());},`subtracting the negation of a large duration from the duration is out of bounds: ${duration}`);}" = true := by kernel_rfl
example : accepts "var duration=Temporal.Duration.from({days:12_000_000_000});assert.throws(RangeError,()=>duration.add(duration));" = false := by kernel_rfl
example : accepts "var duration=Temporal.Duration.from({days:176_000_000_000});assert.throws(RangeError,()=>duration.add(duration));" = false := by kernel_rfl
example : accepts "var duration=Temporal.Duration.from({days:76__000_000_000});assert.throws(RangeError,()=>duration.add(duration));" = false := by kernel_rfl
example : accepts "var duration=Temporal.Duration.from({days:76_000_000_000});assert.throws(RangeError,()=>duration.subtract(duration));" = false := by kernel_rfl
example : accepts "var duration1=Temporal.Duration.from({days:81000000000});var duration2=Temporal.Duration.from({days:63000000000});assert.throws(RangeError,()=>duration1.subtract(duration2));" = false := by kernel_rfl
example : accepts "var duration1=Temporal.Duration.from({days:81000000000});var duration2=Temporal.Duration.from({days:-63000000000});assert.throws(RangeError,()=>duration1.add(duration2));" = false := by kernel_rfl
example : accepts "var one=Temporal.Duration.from({nanoseconds:-9.0071992547409909e+24});var two=Temporal.Duration.from({microseconds:11_0000});assert.throws(RangeError,()=>one.subtract(two));" = false := by kernel_rfl
example : accepts "var one=Temporal.Duration.from({nanoseconds:9.0071992547409909e+24});var two=Temporal.Duration.from({microseconds:120_0000});assert.throws(RangeError,()=>one.add(two));" = false := by kernel_rfl
example : accepts "var one=Temporal.Duration.from({nanoseconds:9.0071992547409909e-24});var two=Temporal.Duration.from({microseconds:92_0000});assert.throws(RangeError,()=>one.add(two));" = false := by kernel_rfl
example : accepts "var one=Temporal.Duration.from({nanoseconds:-9.0071992547409909e+25});var two=Temporal.Duration.from({microseconds:92_0000});assert.throws(RangeError,()=>one.subtract(two));" = false := by kernel_rfl
example : accepts "const maxSec=Number.MAX_SAFE_INTEGER;\nconst maxMs=6_200_000_000_000_000_000;\nconst maxUs=6100000000000000000000;\nconst maxNs=6200000000000000000000000;\nconst durations=[Temporal.Duration.from({seconds:maxSec}),Temporal.Duration.from({milliseconds:maxMs}),Temporal.Duration.from({microseconds:maxUs}),Temporal.Duration.from({nanoseconds:maxNs}),Temporal.Duration.from({seconds:-maxSec}),Temporal.Duration.from({milliseconds:-maxMs}),Temporal.Duration.from({microseconds:-maxUs}),Temporal.Duration.from({nanoseconds:-maxNs}),];\nfor(let duration of durations){assert.throws(RangeError,()=>{duration.subtract(duration.abs());},`subtracting the negation of a large duration from the duration is out of bounds: ${duration}`);}" = false := by kernel_rfl
example : accepts "const maxSec=Number.MAX_SAFE_INTEGER;\nconst maxMs=6_200_000_000_000_000_000;\nconst maxUs=6100000000000000000000;\nconst maxNs=6200000000000000000000000;\nconst durations=[Temporal.Duration.from({seconds:maxSec}),Temporal.Duration.from({milliseconds:maxMs}),Temporal.Duration.from({microseconds:maxUs}),Temporal.Duration.from({nanoseconds:maxNs}),Temporal.Duration.from({seconds:-maxSec}),Temporal.Duration.from({milliseconds:-maxMs}),Temporal.Duration.from({microseconds:-maxUs}),Temporal.Duration.from({nanoseconds:-maxNs}),] for(let duration of durations){assert.throws(RangeError,()=>{duration.add(duration);});}" = false := by kernel_rfl
example : accepts "const maxSec=Number.MAX_SAFE_INTEGER;\nconst maxMs=6_200_000_000_000_000_000;\nconst maxUs=6100000000000000000000;\nconst maxNs=6200000000000000000000000;\nconst durations=[Temporal.Duration.from({seconds:maxSec}),Temporal.Duration.from({milliseconds:maxMs}),Temporal.Duration.from({microseconds:maxUs}),Temporal.Duration.from({nanoseconds:maxNs}),Temporal.Duration.from({seconds:-maxSec}),Temporal.Duration.from({milliseconds:-maxMs}),Temporal.Duration.from({microseconds:-maxUs}),Temporal.Duration.from({nanoseconds:-maxNs}),];\nfor(let duration of durations){assert.throws(RangeError,()=>{duration.subtract(duration.negated());},`subtracting the negated of a large duration from the duration is out of bounds: ${duration}`);}" = false := by kernel_rfl
example : accepts "const maxSec=Number.MAX_SAFE_INTEGER;\nconst maxMs=6_200_000_000_000_000_000;\nconst maxUs=6100000000000000000000;\nconst maxNs=6200000000000000000000000;\nconst durations=[Temporal.Duration.from({seconds:maxSec}),Temporal.Duration.from({milliseconds:maxMs}),Temporal.Duration.from({microseconds:maxNs}),Temporal.Duration.from({nanoseconds:maxNs}),Temporal.Duration.from({seconds:-maxSec}),Temporal.Duration.from({milliseconds:-maxMs}),Temporal.Duration.from({microseconds:-maxUs}),Temporal.Duration.from({nanoseconds:-maxNs}),]\nfor(let duration of durations){assert.throws(RangeError,()=>{duration.add(duration);});}" = false := by kernel_rfl

end JsProof.Test262.TemporalDurationExcess.Examples

#print axioms JsProof.Objects.Temporal.DurationExcess.rejected
#print axioms JsProof.Objects.Temporal.DurationExcess.below
#print axioms JsProof.Objects.Temporal.DurationExcess.unambiguous
#print axioms JsProof.Objects.Temporal.DurationExcess.noResult
#print axioms JsProof.Objects.Temporal.DurationExcess.crossed
#print axioms JsProof.Objects.Temporal.DurationExcess.operand
#print axioms JsProof.Objects.Temporal.DurationExcess.Operand.unique
#print axioms JsProof.Objects.Temporal.DurationExcess.Operand.fixed
#print axioms JsProof.Objects.Temporal.DurationExcess.double
#print axioms JsProof.Test262.TemporalDurationExcess.Context.keep
#print axioms JsProof.Test262.TemporalDurationExcess.Example.context
#print axioms JsProof.Test262.TemporalDurationExcess.recordSlot
#print axioms JsProof.Test262.TemporalDurationExcess.factory
#print axioms JsProof.Test262.TemporalDurationExcess.convert
#print axioms JsProof.Test262.TemporalDurationExcess.invoke
#print axioms JsProof.Test262.TemporalDurationExcess.complete
#print axioms JsProof.Test262.TemporalDurationExcess.access
#print axioms JsProof.Test262.TemporalDurationExcess.prepare
#print axioms JsProof.Test262.TemporalDurationExcess.Loaded.keep
#print axioms JsProof.Test262.TemporalDurationExcess.create
#print axioms JsProof.Test262.TemporalDurationExcess.visit
#print axioms JsProof.Test262.TemporalDurationExcess.loop
#print axioms JsProof.Test262.TemporalDurationExcess.block
#print axioms JsProof.Test262.TemporalDurationExcess.pair
#print axioms JsProof.Test262.TemporalDurationExcess.single
#print axioms JsProof.Test262.TemporalDurationExcess.verified
#print axioms JsProof.Test262.TemporalDurationExcess.realized



#print axioms JsProof.Test262.TemporalDurationExcess.prove
