import Test262TemporalDisplayTable
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalDisplayTable.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const tests=[[new Temporal.PlainTime(3,4,5,0,600),\"03:04:05.0006\"],[new Temporal.PlainTime(),\"00:00:00\"],];for(const [time,expected] of tests){assert.sameValue(time.toString(),expected);assert.sameValue(time.toString({fractionalSecondDigits:'auto'}),expected);}" = true := by kernel_rfl
example : accepts "const tests=[[new Temporal.PlainTime(3,4,5,0,600),\"03:04:05.006\"],[new Temporal.PlainTime(),\"00:00:00\"],];for(const [time,expected] of tests){assert.sameValue(time.toString(),expected);assert.sameValue(time.toString({fractionalSecondDigits:'auto'}),expected);}" = false := by kernel_rfl
example : accepts "const tests=[[new Temporal.PlainTime(3,4,5,0,600),\"03:04:05.0006\"],[new Temporal.PlainTime(),\"00:00:00\"],];for(const [time,expected] of tests){const explicit=time.toString({fractionalSecondDigits:undefined});assert.sameValue(explicit,expected);const implicit=time.toString({});assert.sameValue(implicit,expected);const lambda=time.toString(()=>{});assert.sameValue(lambda,expected);}" = true := by kernel_rfl
example : accepts "const tests=[[new Temporal.PlainTime(3,4,5,0,600),\"03:04:05.0006\"],[new Temporal.PlainTime(),\"00:00:00\"],];for(const [time,expected] of tests){const explicit=time.toString({fractionalSecondDigits:undefined});assert.sameValue(explicit,expected);const implicit=time.toString({});assert.sameValue(implicit,expected);const lambda=time.toString(()\n=>{});assert.sameValue(lambda,expected);}" = false := by kernel_rfl
example : accepts "const tests=[[new Temporal.PlainTime(3,4,5,0,600),\"03:04:05.0006\"],[new Temporal.PlainTime(),\"00:00:00\"],];for(const [time,expected] of tests){const explicit=time.toString({fractionalSecondDigits:undefined});assert.sameValue(explicit,expected);const implicit=time.toString({});assert.sameValue(explicit,expected);const lambda=time.toString(()=>{});assert.sameValue(lambda,expected);}" = false := by kernel_rfl
example : accepts "const blank=new Temporal.Duration(1);const tests=[[blank,'P1Y']];for(const [time,expected] of tests){assert.sameValue(time.toString(),expected);assert.sameValue(time.toString({fractionalSecondDigits:'auto'}),expected);}" = true := by kernel_rfl
example : accepts "const blank=new Temporal.Duration(1);const tests=[[pos,'P1Y']];for(const [time,expected] of tests){assert.sameValue(time.toString(),expected);assert.sameValue(time.toString({fractionalSecondDigits:'auto'}),expected);}" = false := by kernel_rfl
example : accepts "const time=new Temporal.PlainTime(0,3,7);const tests=[['minute','00:03'],['millisecond','00:03:07.000']];for(const [smallestUnit,expected] of tests){const string=time.toString({smallestUnit,fractionalSecondDigits:1,});assert.sameValue(string,expected,`smallestUnit: \"${smallestUnit}\" overrides fractionalSecondDigits`);}assert.throws(RangeError,()=>time.toString({smallestUnit:'day',fractionalSecondDigits:1,}));" = true := by kernel_rfl
example : accepts "const time=new Temporal.PlainTime(0,3,7);const tests=[['minute','00:03'],['millisecond','00:03:07.000']];for(const [smallestUnit,expected] of tests){const string=time.toString({smallestUnit,fractionalSecondDigits:1,});assert.sameValue(string,expected,`smallestUnit: \"${smallestUnit}\" overrides fractionalSecondDigits`);}assert.throws(RangeError,()=>time.toString({smallestUnit:'second',fractionalSecondDigits:1,}));" = false := by kernel_rfl
example : accepts "const time=new Temporal.PlainTime(0,3,7);const tests=[['minute','00:03'],['millisecond','00:03:07.0']];for(const [smallestUnit,expected] of tests){const string=time.toString({smallestUnit,fractionalSecondDigits:1,});assert.sameValue(string,expected,`smallestUnit: \"${smallestUnit}\" overrides fractionalSecondDigits`);}assert.throws(RangeError,()=>time.toString({smallestUnit:'day',fractionalSecondDigits:1,}));" = false := by kernel_rfl
example : accepts "const tests=[[new Temporal.Duration(0,0,0,0,0,1,81),'PT1M81S','PT1M81.000000000S']];for(const [time,unbalancedAuto,unbalancedFull] of tests){assert.sameValue(time.toString(),unbalancedAuto,`${unbalancedAuto} should not be balanced with no arguments`,);assert.sameValue(time.toString({fractionalSecondDigits:9}),unbalancedFull,`${unbalancedAuto} should not be balanced with fractionalSecondDigits: 9`,);assert.sameValue(time.toString({smallestUnit:\"nanoseconds\"}),unbalancedFull,`${unbalancedAuto} should not be balanced with smallestUnit: nanoseconds`,);}" = true := by kernel_rfl
example : accepts "const tests=[[new Temporal.Duration(0,0,0,0,0,1,81),'PT2M21S','PT1M81.000000000S']];for(const [time,unbalancedAuto,unbalancedFull] of tests){assert.sameValue(time.toString(),unbalancedAuto,`${unbalancedAuto} should not be balanced with no arguments`,);assert.sameValue(time.toString({fractionalSecondDigits:9}),unbalancedFull,`${unbalancedAuto} should not be balanced with fractionalSecondDigits: 9`,);assert.sameValue(time.toString({smallestUnit:\"nanoseconds\"}),unbalancedFull,`${unbalancedAuto} should not be balanced with smallestUnit: nanoseconds`,);}" = false := by kernel_rfl
example : accepts "const tests=[[new Temporal.Duration(0,0,0,0,0,1,81),'PT1M81S','PT1M81.000000000S']];for(const [time,unbalancedAuto,unbalancedFull] of tests){assert.sameValue(time.toString(),unbalancedAuto,`${call()} should not be balanced with no arguments`,);assert.sameValue(time.toString({fractionalSecondDigits:9}),unbalancedFull,`${unbalancedAuto} should not be balanced with fractionalSecondDigits: 9`,);assert.sameValue(time.toString({smallestUnit:\"nanoseconds\"}),unbalancedFull,`${unbalancedAuto} should not be balanced with smallestUnit: nanoseconds`,);}" = false := by kernel_rfl

end JsProof.Test262.TemporalDisplayTable.Examples


#print axioms JsProof.Test262.TemporalDisplayTable.introduce
#print axioms JsProof.Test262.TemporalDisplayTable.select
#print axioms JsProof.Test262.TemporalDisplayTable.Ready.keep
#print axioms JsProof.Test262.TemporalDisplayTable.make
#print axioms JsProof.Test262.TemporalDisplayTable.writes
#print axioms JsProof.Test262.TemporalDisplayTable.steps
#print axioms JsProof.Test262.TemporalDisplayTable.names
#print axioms JsProof.Test262.TemporalDisplayTable.unpacked
#print axioms JsProof.Test262.TemporalDisplayTable.walk
#print axioms JsProof.Test262.TemporalDisplayTable.finish
#print axioms JsProof.Test262.TemporalDisplayTable.verified
#print axioms JsProof.Test262.TemporalDisplayTable.realized


#print axioms JsProof.Test262.TemporalDisplayTable.prove
