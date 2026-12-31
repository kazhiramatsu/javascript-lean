import Test262TemporalCalendarSum
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalCalendarSum.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const blank=new Temporal.Duration();const withYears=new Temporal.Duration(2);const ok=new Temporal.Duration(0,0,0,7);assert.throws(RangeError,()=>withYears.add(blank),'should not add to receiver with years');assert.throws(RangeError,()=>ok.add(withYears),'should not add duration with years');assert.throws(RangeError,()=>ok.add({months:4}),'should not add property bag with months');assert.throws(RangeError,()=>ok.add('P7W'),'should not add string with weeks');" = true := by kernel_rfl
example : accepts "const blank=new Temporal.Duration();const withYears=new Temporal.Duration(2);const ok=new Temporal.Duration(0,0,0,7);assert.throws(RangeError,()=>withYears.subtract(blank),'should not subtract from receiver with years');assert.throws(RangeError,()=>ok.subtract(withYears),'should not subtract duration with years');assert.throws(RangeError,()=>ok.subtract({months:-4}),'should not subtract property bag with months');assert.throws(RangeError,()=>ok.subtract('P9W'),'should not subtract string with weeks');" = true := by kernel_rfl
example : accepts "const blank=new Temporal.Duration();const withYears=new Temporal.Duration(2);const ok=new Temporal.Duration(0,0,0,7);assert.throws(RangeError,()=>ok.add('P5Y'),'should not add string with years');" = true := by kernel_rfl
example : accepts "const blank=new Temporal.Duration();const withYears=new Temporal.Duration(0);const ok=new Temporal.Duration(0,0,0,7);assert.throws(RangeError,()=>withYears.add(blank),'should not add to receiver with years');assert.throws(RangeError,()=>ok.add(withYears),'should not add duration with years');assert.throws(RangeError,()=>ok.add({months:4}),'should not add property bag with months');assert.throws(RangeError,()=>ok.add('P7W'),'should not add string with weeks');" = false := by kernel_rfl
example : accepts "const blank=new Temporal.Duration();const withYears=new Temporal.Duration(2);const ok=new Temporal.Duration(0,0,0,7);assert.throws(RangeError,()=>withYears.add(blank),'should not add to receiver with years');assert.throws(RangeError,()=>ok.add(withYears),'should not add duration with years');assert.throws(RangeError,()=>ok.add({months:0}),'should not add property bag with months');assert.throws(RangeError,()=>ok.add('P7W'),'should not add string with weeks');" = false := by kernel_rfl
example : accepts "const blank=new Temporal.Duration();const withYears=new Temporal.Duration(2);const ok=new Temporal.Duration(0,0,0,7);assert.throws(RangeError,()=>withYears.add(blank),'should not add to receiver with years');assert.throws(RangeError,()=>ok.add(withYears),'should not add duration with years');assert.throws(RangeError,()=>ok.add({months:4}),'should not add property bag with months');assert.throws(RangeError,()=>ok.add('P7D'),'should not add string with weeks');" = false := by kernel_rfl
example : accepts "const blank=new Temporal.Duration();const withYears=new Temporal.Duration(2);const ok=new Temporal.Duration(0,0,0,7);assert.throws(RangeError,()=>withYears.subtract(blank),'should not subtract from receiver with years');assert.throws(RangeError,()=>ok.subtract(withYears),'should not subtract duration with years');assert.throws(RangeError,()=>ok.subtract({months:-4}),'should not subtract property bag with months');assert.throws(RangeError,()=>ok.subtract('PT9M'),'should not subtract string with weeks');" = false := by kernel_rfl
example : accepts "const blank=new Temporal.Duration();const withYears=new Temporal.Duration(2);const ok=new Temporal.Duration(0,0,0,7);assert.throws(RangeError,()=>withYears.subtract(blank),'should not subtract from receiver with years');assert.throws(RangeError,()=>ok.subtract(withYears),'should not subtract duration with years');assert.throws(RangeError,()=>ok.subtract({months:-4}),'should not subtract property bag with months');assert.throws(RangeError,()=>ok.subtract('9W'),'should not subtract string with weeks');" = false := by kernel_rfl
example : accepts "const blank=new Temporal.Duration();const withYears=new Temporal.Duration(2);const ok=new Temporal.Duration(0,0,0,7);assert.throws(TypeError,()=>withYears.add(blank),'should not add to receiver with years');assert.throws(RangeError,()=>ok.add(withYears),'should not add duration with years');assert.throws(RangeError,()=>ok.add({months:4}),'should not add property bag with months');assert.throws(RangeError,()=>ok.add('P7W'),'should not add string with weeks');" = false := by kernel_rfl
example : accepts "const blank=new Temporal.Duration();const withYears=new Temporal.Duration(2);const ok=new Temporal.Duration(0,0,0,7);assert.throws(RangeError,()=>withYears.add(withMonths),'should not add to receiver with years');assert.throws(RangeError,()=>ok.add(withYears),'should not add duration with years');assert.throws(RangeError,()=>ok.add({months:4}),'should not add property bag with months');assert.throws(RangeError,()=>ok.add('P7W'),'should not add string with weeks');" = false := by kernel_rfl
example : accepts "const blank=new Temporal.Duration();const withYears=new Temporal.Duration(2);const ok=new Temporal.Duration(0,0,0,7);assert.throws(RangeError,()=>withYears.add(blank),'should not subtract from receiver with years');assert.throws(RangeError,()=>ok.subtract(withYears),'should not subtract duration with years');assert.throws(RangeError,()=>ok.subtract({months:-4}),'should not subtract property bag with months');assert.throws(RangeError,()=>ok.subtract('P9W'),'should not subtract string with weeks');" = false := by kernel_rfl
example : accepts "const blank=new Temporal.Duration();const withYears=new Temporal.Duration(2);const ok=new Temporal.Duration(0,0,0,7);assert.throws(RangeError,()=>withYears.add(blank),'should not add to receiver with years');assert.throws(RangeError,()=>ok.add(withYears),'should not add duration with years');assert.throws(RangeError,()=>ok.add({months:4}),'should not add property bag with months');assert.throws(RangeError,()=>ok.add('P7W'),'should not add string with weeks');const blank=new Temporal.Duration();const withYears=new Temporal.Duration(2);const ok=new Temporal.Duration(0,0,0,7);" = false := by kernel_rfl
example : accepts "const blank=new Temporal.Duration();const withYears=new Temporal.Duration(2);const ok=new Temporal.Duration(0,0,0,7);" = false := by kernel_rfl
example : accepts "const blank=new Temporal.Duration();const withYears=new Temporal.Duration(2);const ok=new Temporal.Duration(0,0,0,7);assert.throws(RangeError,()\n=>withYears.subtract(blank),'should not subtract from receiver with years');assert.throws(RangeError,()=>ok.subtract(withYears),'should not subtract duration with years');assert.throws(RangeError,()=>ok.subtract({months:-4}),'should not subtract property bag with months');assert.throws(RangeError,()=>ok.subtract('P9W'),'should not subtract string with weeks');" = false := by kernel_rfl
example : accepts "const blank=new Temporal.Duration();const withYears=new Temporal.Duration(2);const ok=new Temporal.Duration(0,0,0,7);assert.throws(RangeError,()=>withYears.add(blank),'should not add to receiver with years');assert.throws(RangeError,()=>ok.add(withYears),'should not add duration with years');assert.throws(RangeError,()=>ok.add({months:4}),'should not add property bag with months');assert.throws(RangeError,()=>ok.add('P7W'),'should not add string with weeks');0;" = false := by kernel_rfl

end JsProof.Test262.TemporalCalendarSum.Examples

#print axioms JsProof.Objects.Temporal.CalendarSum.none_iff
#print axioms JsProof.Objects.Temporal.CalendarSum.excluded
#print axioms JsProof.Test262.TemporalCalendarSum.Home.keep
#print axioms JsProof.Test262.TemporalCalendarSum.present
#print axioms JsProof.Test262.TemporalCalendarSum.LiveBindings.keep
#print axioms JsProof.Test262.TemporalCalendarSum.LiveBindings.add
#print axioms JsProof.Test262.TemporalCalendarSum.declare
#print axioms JsProof.Test262.TemporalCalendarSum.stringInput
#print axioms JsProof.Test262.TemporalCalendarSum.convert
#print axioms JsProof.Test262.TemporalCalendarSum.rejectCall
#print axioms JsProof.Test262.TemporalCalendarSum.trace
#print axioms JsProof.Test262.TemporalCalendarSum.verified
#print axioms JsProof.Test262.TemporalCalendarSum.realized

#print axioms JsProof.Test262.TemporalCalendarSum.prove
