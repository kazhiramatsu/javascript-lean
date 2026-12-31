import Test262TemporalDurationPeak
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalDurationPeak.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const instance=new Temporal.Duration();const maxCases=[[{seconds:9007199254740991,nanoseconds:999999999},\"trial\"],];for(const [arg,descr] of maxCases){const result=instance.add(arg);assert.sameValue(result.total(\"seconds\"),9007199254740991.999999999,`operation succeeds with ${descr}`);}const minCases=[[\"-PT9007199254740991.999999999S\",\"trial\"],];for(const [arg,descr] of minCases){const result=instance.add(arg);assert.sameValue(result.total(\"seconds\"),-9007199254740991.999999999,`operation succeeds with ${descr}`);}" = true := by kernel_rfl
example : accepts "const instance=new Temporal.Duration();const maxCases=[[{seconds:9007199254740991,nanoseconds:999999999},\"trial\"],];for(const [arg,descr] of maxCases){const result=instance.subtract(arg);assert.sameValue(result.with({years:0,months:0,weeks:0}).total(\"seconds\"),-9007199254740991.999999999,`operation succeeds with ${descr}`);}const minCases=[[\"-PT9007199254740991.999999999S\",\"trial\"],];for(const [arg,descr] of minCases){const result=instance.subtract(arg);assert.sameValue(result.with({years:0,months:0,weeks:0}).total(\"seconds\"),9007199254740991.999999999,`operation succeeds with ${descr}`);}" = true := by kernel_rfl
example : accepts "const maxCases=[[{seconds:9007199254740991,nanoseconds:999999999},\"trial\"],];for(const [arg,descr] of maxCases){const result1=Temporal.Duration.compare(arg,new Temporal.Duration());assert.sameValue(result1,1,`operation succeeds with ${descr} (first argument)`);const result2=Temporal.Duration.compare(new Temporal.Duration(),arg);assert.sameValue(result2,-1,`operation succeeds with ${descr} (second argument)`);}const minCases=[[\"-PT9007199254740991.999999999S\",\"trial\"],];for(const [arg,descr] of minCases){const result1=Temporal.Duration.compare(arg,new Temporal.Duration());assert.sameValue(result1,-1,`operation succeeds with ${descr} (first argument)`);const result2=Temporal.Duration.compare(new Temporal.Duration(),arg);assert.sameValue(result2,1,`operation succeeds with ${descr} (second argument)`);}" = true := by kernel_rfl
example : accepts "const maxCases=[[{seconds:9007199254740991,nanoseconds:999999999},\"trial\"],];for(const [arg,descr] of maxCases){const result=Temporal.Duration.from(arg);assert.sameValue(result.with({years:0,months:0,weeks:0}).total(\"seconds\"),9007199254740991.999999999,`operation succeeds with ${descr}`);}const minCases=[[\"-PT9007199254740991.999999999S\",\"trial\"],];for(const [arg,descr] of minCases){const result=Temporal.Duration.from(arg);assert.sameValue(result.with({years:0,months:0,weeks:0}).total(\"seconds\"),-9007199254740991.999999999,`operation succeeds with ${descr}`);}" = true := by kernel_rfl
example : accepts "const instance=new Temporal.Duration();const maxCases=[[{seconds:9007199254740991,nanoseconds:999999999},\"trial\"],];for(const [arg,descr] of maxCases){const result=instance.subtract(arg);assert.sameValue(result.with({years:0,months:0,weeks:0}).total(\"seconds\"),9007199254740991.999999999,`operation succeeds with ${descr}`);}const minCases=[[\"-PT9007199254740991.999999999S\",\"trial\"],];for(const [arg,descr] of minCases){const result=instance.subtract(arg);assert.sameValue(result.with({years:0,months:0,weeks:0}).total(\"seconds\"),9007199254740991.999999999,`operation succeeds with ${descr}`);}" = false := by kernel_rfl
example : accepts "const maxCases=[[{seconds:9007199254740991,nanoseconds:999999999},\"trial\"],];for(const [arg,descr] of maxCases){const result=Temporal.Duration.from(arg);assert.sameValue(result.with({years:0,months:0,weeks:0}).total(\"seconds\"),9007199254740991.999999999,`operation succeeds with ${descr}`);}const minCases=[[\"-PT9007199254740991.999999998S\",\"trial\"],];for(const [arg,descr] of minCases){const result=Temporal.Duration.from(arg);assert.sameValue(result.with({years:0,months:0,weeks:0}).total(\"seconds\"),-9007199254740991.999999999,`operation succeeds with ${descr}`);}" = false := by kernel_rfl
example : accepts "const maxCases=[[{seconds:9007199254740991,nanoseconds:999999999},\"trial\"],];for(const [arg,descr] of maxCases){const result1=Temporal.Duration.compare(new Temporal.Duration(),arg);assert.sameValue(result1,1,`operation succeeds with ${descr} (first argument)`);const result2=Temporal.Duration.compare(new Temporal.Duration(),arg);assert.sameValue(result2,-1,`operation succeeds with ${descr} (second argument)`);}const minCases=[[\"-PT9007199254740991.999999999S\",\"trial\"],];for(const [arg,descr] of minCases){const result1=Temporal.Duration.compare(arg,new Temporal.Duration());assert.sameValue(result1,-1,`operation succeeds with ${descr} (first argument)`);const result2=Temporal.Duration.compare(new Temporal.Duration(),arg);assert.sameValue(result2,1,`operation succeeds with ${descr} (second argument)`);}" = false := by kernel_rfl
example : accepts "const maxCases=[[{seconds:9007199254740991,nanoseconds:999999999},\"trial\"],];for(const [arg,descr] of maxCases){const result1=Temporal.Duration.compare(arg,new Temporal.Duration());assert.sameValue(result1,1,`operation succeeds with ${descr} (first argument)`);const result2=Temporal.Duration.compare(new Temporal.Duration(),arg);assert.sameValue(result2,1,`operation succeeds with ${descr} (second argument)`);}const minCases=[[\"-PT9007199254740991.999999999S\",\"trial\"],];for(const [arg,descr] of minCases){const result1=Temporal.Duration.compare(arg,new Temporal.Duration());assert.sameValue(result1,-1,`operation succeeds with ${descr} (first argument)`);const result2=Temporal.Duration.compare(new Temporal.Duration(),arg);assert.sameValue(result2,1,`operation succeeds with ${descr} (second argument)`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration();const maxCases=[[{seconds:9007199254740991,nanoseconds:999999999},\"trial\"],];for(const [arg,descr] of maxCases){const result=instance.add(arg);assert.sameValue(result.total(\"seconds\"),9007199254740991.999999998,`operation succeeds with ${descr}`);}const minCases=[[\"-PT9007199254740991.999999999S\",\"trial\"],];for(const [arg,descr] of minCases){const result=instance.add(arg);assert.sameValue(result.total(\"seconds\"),-9007199254740991.999999999,`operation succeeds with ${descr}`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration();const maxCases=[[{seconds:9007199254740991,nanoseconds:999999999},\"trial\"],];for(const [arg,descr] of maxCases){const result=instance.subtract(arg);assert.sameValue(result.with({years:0,months:0,days:0}).total(\"seconds\"),-9007199254740991.999999999,`operation succeeds with ${descr}`);}const minCases=[[\"-PT9007199254740991.999999999S\",\"trial\"],];for(const [arg,descr] of minCases){const result=instance.subtract(arg);assert.sameValue(result.with({years:0,months:0,weeks:0}).total(\"seconds\"),9007199254740991.999999999,`operation succeeds with ${descr}`);}" = false := by kernel_rfl
example : accepts "const maxCases=[[{seconds:9007199254740991,nanoseconds:999999999},\"trial\"],];for(const [arg,descr] of maxCases){const result=Temporal.Duration.from(arg);assert.sameValue(result.with({years:0,months:0,weeks:0}).total(\"seconds\"),9007199254740991.999999999,`operation succeeds with ${descr}`);}const minCases=[[\"-PT9007199254740991.999999999S\",\"trial\"],];for(const [arg,descr] of maxCases){const result=Temporal.Duration.from(arg);assert.sameValue(result.with({years:0,months:0,weeks:0}).total(\"seconds\"),-9007199254740991.999999999,`operation succeeds with ${descr}`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration();const maxCases=[[{seconds:9007199254740991,nanoseconds:999999999},\"trial\"],];for(const [arg,descr] of maxCases){const result=instance.add(arg);assert.sameValue(result.total(\"seconds\"),9007199254740991.999999999,`operation succeeds with ${arg}`);}const minCases=[[\"-PT9007199254740991.999999999S\",\"trial\"],];for(const [arg,descr] of minCases){const result=instance.add(arg);assert.sameValue(result.total(\"seconds\"),-9007199254740991.999999999,`operation succeeds with ${descr}`);}" = false := by kernel_rfl
example : accepts "const maxCases=[[{seconds:9007199254740991,nanoseconds:999999999},\"trial\"],];for(const [arg,descr] of maxCases){const copy=Temporal.Duration.from(arg);assert.sameValue(result.with({years:0,months:0,weeks:0}).total(\"seconds\"),9007199254740991.999999999,`operation succeeds with ${descr}`);}const minCases=[[\"-PT9007199254740991.999999999S\",\"trial\"],];for(const [arg,descr] of minCases){const result=Temporal.Duration.from(arg);assert.sameValue(result.with({years:0,months:0,weeks:0}).total(\"seconds\"),-9007199254740991.999999999,`operation succeeds with ${descr}`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration();const maxCases=[[{seconds:9007199254740991,nanoseconds:999999998},\"trial\"],];for(const [arg,descr] of maxCases){const result=instance.subtract(arg);assert.sameValue(result.with({years:0,months:0,weeks:0}).total(\"seconds\"),-9007199254740991.999999999,`operation succeeds with ${descr}`);}const minCases=[[\"-PT9007199254740991.999999999S\",\"trial\"],];for(const [arg,descr] of minCases){const result=instance.subtract(arg);assert.sameValue(result.with({years:0,months:0,weeks:0}).total(\"seconds\"),9007199254740991.999999999,`operation succeeds with ${descr}`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.Duration();const maxCases=[[{seconds:9007199254740991,nanoseconds:999999999},\"trial\"],];for(const [arg,descr] of maxCases){const result=instance.add(arg);assert.sameValue(result.total(\"seconds\"),9007199254740991.999999999,`operation succeeds with ${descr}`);}const minCases=[[\"-PT9007199254740991.999999999S\",\"trial\"],];for(const [arg,descr] of minCases){const result=instance.add(arg);assert.sameValue(result.total(\"seconds\"),-9007199254740991.999999999,`operation succeeds with ${descr}`);}1;" = false := by kernel_rfl

end JsProof.Test262.TemporalDurationPeak.Examples

#print axioms JsProof.Test262.TemporalDurationPeak.Peak.boundary
#print axioms JsProof.Test262.TemporalDurationPeak.reference
#print axioms JsProof.Test262.TemporalDurationPeak.total
#print axioms JsProof.Test262.TemporalDurationPeak.patch_exact
#print axioms JsProof.Test262.TemporalDurationPeak.magnitude_ok
#print axioms JsProof.Test262.TemporalDurationPeak.measured
#print axioms JsProof.Test262.TemporalDurationPeak.Context.keep
#print axioms JsProof.Test262.TemporalDurationPeak.Example.context
#print axioms JsProof.Test262.TemporalDurationPeak.applyPatch
#print axioms JsProof.Test262.TemporalDurationPeak.change
#print axioms JsProof.Test262.TemporalDurationPeak.secondsOption
#print axioms JsProof.Test262.TemporalDurationPeak.observe
#print axioms JsProof.Test262.TemporalDurationPeak.empty
#print axioms JsProof.Test262.TemporalDurationPeak.build
#print axioms JsProof.Test262.TemporalDurationPeak.two
#print axioms JsProof.Test262.TemporalDurationPeak.compareOne
#print axioms JsProof.Test262.TemporalDurationPeak.comparisons
#print axioms JsProof.Test262.TemporalDurationPeak.math
#print axioms JsProof.Test262.TemporalDurationPeak.reverseSign
#print axioms JsProof.Test262.TemporalDurationPeak.arithmetic
#print axioms JsProof.Test262.TemporalDurationPeak.Active.keep
#print axioms JsProof.Test262.TemporalDurationPeak.outcome
#print axioms JsProof.Test262.TemporalDurationPeak.visit
#print axioms JsProof.Test262.TemporalDurationPeak.loop
#print axioms JsProof.Test262.TemporalDurationPeak.ran
#print axioms JsProof.Test262.TemporalDurationPeak.init
#print axioms JsProof.Test262.TemporalDurationPeak.verified
#print axioms JsProof.Test262.TemporalDurationPeak.realized


#print axioms JsProof.Test262.TemporalDurationPeak.prove
