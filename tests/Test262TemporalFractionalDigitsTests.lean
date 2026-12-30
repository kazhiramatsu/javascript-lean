import Test262TemporalFractionalDigits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalFractionalDigits.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const time=new Temporal.PlainTime(7,0,1,234,567,891);assert.sameValue(time.toString({fractionalSecondDigits:2.5}),\"07:00:01.23\");" = true := by kernel_rfl
example : accepts "const time=new Temporal.PlainTime(7,0,1,234,567,891);assert.sameValue(time.toString({fractionalSecondDigits:2.5}),\"07:00:01.24\");" = false := by kernel_rfl
example : accepts "const time=new Temporal.PlainTime(7,0,1,234,567,891);assert.sameValue(time.toString({fractionalSecondDigits:9.7}),\"07:00:01.234567891\");" = true := by kernel_rfl
example : accepts "const time=new Temporal.PlainTime(7,0,1,234,567,891);assert.sameValue(time.toString({fractionalSecondDigits:-0}),\"07:00:01\");" = true := by kernel_rfl
example : accepts "const time=new Temporal.PlainTime(7,0,1,234,567,891);assert.throws(RangeError,()=>time.toString({fractionalSecondDigits:-0.6}),\"range −∞\");" = true := by kernel_rfl
example : accepts "const time=new Temporal.PlainTime(7,0,1,234,567,891);assert.throws(RangeError,()=>time.toString({fractionalSecondDigits:NaN}),\"range −∞\");" = true := by kernel_rfl
example : accepts "const time=new Temporal.PlainTime(7,0,1,234,567,891);assert.throws(RangeError,()=>time.toString({fractionalSecondDigits:Infinity}),\"range −∞\");" = true := by kernel_rfl
example : accepts "const time=new Temporal.PlainTime(7,0,1,234,567,891);assert.throws(RangeError,()=>time.toString({fractionalSecondDigits:-Infinity}),\"range −∞\");" = true := by kernel_rfl
example : accepts "const time=new Temporal.PlainTime(7,0,1,234,567,891);assert.throws(RangeError,()=>time.toString({fractionalSecondDigits:11}),\"range −∞\");" = true := by kernel_rfl
example : accepts "const time=new Temporal.PlainTime(7,0,1,234,567,891);assert.throws(RangeError,()=>time.toString({fractionalSecondDigits:9.9}),\"range −∞\");" = false := by kernel_rfl
example : accepts "const time=new Temporal.PlainTime(7,0,1,234,567,891);assert.throws(RangeError,()=>time.toString({fractionalSecondDigits:2}),\"range −∞\");" = false := by kernel_rfl
example : accepts "const beforeEpoch=new Temporal.Instant(-1_001n);assert.sameValue(beforeEpoch.toString({fractionalSecondDigits:5}),\"1969-12-31T23:59:59.99999Z\");" = true := by kernel_rfl
example : accepts "const blank = new Temporal.Duration(0,5);assert.sameValue(blank.toString({smallestUnit:\"seconds\"}),\"P5MT0S\");" = true := by kernel_rfl
example : accepts "const date1 = new Temporal.PlainDate(1980,2,29);assert.sameValue(date1.toString(),\"1980-02-29\");" = true := by kernel_rfl
example : accepts "const time=new Temporal.PlainTime(7,0,1,234,567,891);let string = time.toString({fractionalSecondDigits:1});assert.sameValue(string,\"07:00:01.2\");string = time.toString({fractionalSecondDigits:2});assert.sameValue(string,\"07:00:01.23\");" = true := by kernel_rfl
example : accepts "const time=new Temporal.PlainTime(7,0,1,234,567,891);string = time.toString({fractionalSecondDigits:1});assert.sameValue(string,\"07:00:01.2\");" = false := by kernel_rfl
example : accepts "const time=new Temporal.PlainTime(7,0,1,234,567,891);const time=new Temporal.PlainTime(7,0,1,234,567,891);assert.sameValue(time.toString({fractionalSecondDigits:2}),\"07:00:01.23\");" = false := by kernel_rfl
example : accepts "const time=new Temporal.PlainTime(7,0,1,234,567,891);assert.throws(RangeError,()\n=>time.toString({fractionalSecondDigits:11}),\"range −∞\");" = false := by kernel_rfl

end JsProof.Test262.TemporalFractionalDigits.Examples

#print axioms JsProof.Objects.Temporal.FractionalDigits.numeric_iff
#print axioms JsProof.Objects.Temporal.FractionalDigits.fixed
#print axioms JsProof.Objects.Temporal.FractionalDigits.positive
#print axioms JsProof.Objects.Temporal.FractionalDigits.negZero
#print axioms JsProof.Objects.Temporal.FractionalDigits.zero
#print axioms JsProof.Objects.Temporal.FractionalDigits.truncation
#print axioms JsProof.Objects.Temporal.FractionalDigits.atMost
#print axioms JsProof.Objects.Temporal.FractionalDigits.same_day
#print axioms JsProof.Objects.Temporal.FractionalDigits.rounded
#print axioms JsProof.Objects.Temporal.FractionalDigits.fraction_length
#print axioms JsProof.Objects.Temporal.FractionalDigits.encoded
#print axioms JsProof.Objects.Temporal.FractionalDigits.fixed_width
#print axioms JsProof.Test262.TemporalFractionalDigits.floor
#print axioms JsProof.Test262.TemporalFractionalDigits.invalid
#print axioms JsProof.Test262.TemporalFractionalDigits.unit_overrides
#print axioms JsProof.Test262.TemporalFractionalDigits.displayed
#print axioms JsProof.Test262.TemporalFractionalDigits.traversed
#print axioms JsProof.Test262.TemporalFractionalDigits.measured_ok
#print axioms JsProof.Test262.TemporalFractionalDigits.judged
#print axioms JsProof.Test262.TemporalFractionalDigits.finish
#print axioms JsProof.Test262.TemporalFractionalDigits.invoke
#print axioms JsProof.Test262.TemporalFractionalDigits.declared
#print axioms JsProof.Test262.TemporalFractionalDigits.updated
#print axioms JsProof.Test262.TemporalFractionalDigits.stored
#print axioms JsProof.Test262.TemporalFractionalDigits.Known.keep
#print axioms JsProof.Test262.TemporalFractionalDigits.Known.add
#print axioms JsProof.Test262.TemporalFractionalDigits.create
#print axioms JsProof.Test262.TemporalFractionalDigits.runs
#print axioms JsProof.Test262.TemporalFractionalDigits.verified
#print axioms JsProof.Test262.TemporalFractionalDigits.realized

#print axioms JsProof.Test262.TemporalFractionalDigits.prove
