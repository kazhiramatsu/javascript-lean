import Test262TemporalLargeShift
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalLargeShift.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : accepts "const instance=new Temporal.PlainYearMonth(1907,7);const cases=[[{years:300000000},\"advance\"],[{years:-300000000},\"back\"],];for(const [arg,descr] of cases){assert.throws(RangeError,()=>instance.add(arg),`${descr} put the result out of range`);}" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDate(1979,4,23);const cases=[[{years:300000000},\"advance\"],[{years:-300000000},\"back\"],[{weeks:4000000000,days:45000000000},\"wide\"],[{days:-40000000000,weeks:-4000000000},\"early\"],];for(const [arg,descr] of cases){assert.throws(RangeError,()=>instance.add(arg),`${descr} put the result out of range`);}" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDateTime(2024,2,29,12);const cases=[[{weeks:4000000000,days:45000000000},\"wide\"],[{days:-40000000000,weeks:-4000000000},\"early\"],[{years:300000000},\"advance\"],[{years:-300000000},\"back\"],];for(const [arg,descr] of cases){assert.throws(RangeError,()=>instance.subtract(arg),`${descr} put the result out of range`);}" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainYearMonth(1972,2);const cases=[[{years:300000000},\"advance\"],[{years:-300000000},\"back\"],];for(const [arg,descr] of cases){assert.throws(RangeError,()=>instance.subtract(arg),`${descr} put the result out of range`);}" = true := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDate(2000,1,1);const cases=[];for(const [arg,descr] of cases){assert.throws(RangeError,()=>instance.add(arg),`${descr} put the result out of range`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainYearMonth(1907,7);const cases=[[{weeks:4000000000,days:45000000000},\"wide\"],[{days:-40000000000,weeks:-4000000000},\"early\"],];for(const [arg,descr] of cases){assert.throws(RangeError,()=>instance.add(arg),`${descr} put the result out of range`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainYearMonth(1907,7);const cases=[[{years:2},\"advance\"],[{years:-300000000},\"back\"],];for(const [arg,descr] of cases){assert.throws(RangeError,()=>instance.add(arg),`${descr} put the result out of range`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainYearMonth(1907,7);const cases=[[{years:5000000000},\"advance\"],[{years:-300000000},\"back\"],];for(const [arg,descr] of cases){assert.throws(RangeError,()=>instance.add(arg),`${descr} put the result out of range`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainYearMonth(1907,7);const cases=[[{day:300000000},\"advance\"],[{years:-300000000},\"back\"],];for(const [arg,descr] of cases){assert.throws(RangeError,()=>instance.add(arg),`${descr} put the result out of range`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDate(1979,4,23);const cases=[[{years:300000000},\"advance\"],[{years:-300000000},\"back\"],[{weeks:4000000000,days:-45000000000},\"wide\"],[{days:-40000000000,weeks:-4000000000},\"early\"],];for(const [arg,descr] of cases){assert.throws(RangeError,()=>instance.add(arg),`${descr} put the result out of range`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDate(1979,4,23);const cases=[[{years:300000000},\"advance\"],[{years:-300000000},\"back\"],[{weeks:4000000000,days:160000000000},\"wide\"],[{days:-40000000000,weeks:-4000000000},\"early\"],];for(const [arg,descr] of cases){assert.throws(RangeError,()=>instance.add(arg),`${descr} put the result out of range`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDateTime(2024,2,29,12);const cases=[[{weeks:4000000000,days:45000000000},\"wide\"],[{days:-40000000000,weeks:-4000000000},\"early\"],[{years:300000000},\"advance\"],[{years:-300000000},\"back\"],];for(const [arg,descr] of cases){assert.throws(RangeError,()=>instance.until(arg),`${descr} put the result out of range`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDate(1979,4,23);const cases=[[{years:300000000},\"advance\"],[{years:-300000000},\"back\"],[{weeks:4000000000,days:45000000000},\"wide\"],[{days:-40000000000,weeks:-4000000000},\"early\"],];for(const [arg,descr] of cases){assert.throws(TypeError,()=>instance.add(arg),`${descr} put the result out of range`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainYearMonth(1907,7);const cases=[[{years:300000000},\"advance\"],[{years:-300000000},\"back\"],];for(const [arg,descr] of cases){assert.throws(RangeError,()=>instance.add(descr),`${descr} put the result out of range`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDateTime(2024,2,29,12);const cases=[[{weeks:4000000000,days:45000000000},\"wide\"],[{days:-40000000000,weeks:-4000000000},\"early\"],[{years:300000000},\"advance\"],[{years:-300000000},\"back\"],];for(const [arg,descr] of more){assert.throws(RangeError,()=>instance.subtract(arg),`${descr} put the result out of range`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDate(1979,4,23);const cases=[[{years:300000000},\"advance\"],[{years:-300000000},\"back\"],[{weeks:4000000000,days:45000000000},\"wide\"],[{days:-40000000000,weeks:-4000000000},\"early\"],];for(const [arg,descr] of cases){assert.throws(RangeError,()=>instance.add(arg),`${arg} put the result out of range`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainDate(1979,4,23);const cases=[[{years:300000000},\"advance\"],[{years:-300000000},\"back\"],[{weeks:4000000000,days:45000000000},\"wide\"],[{days:-40000000000,weeks:-4000000000},\"early\"],];for(const [arg,descr] of cases){assert.throws(RangeError,()\n=>instance.add(arg),`${descr} put the result out of range`);}" = false := by kernel_rfl
example : accepts "const instance=new Temporal.PlainYearMonth(1907,7);const cases=[[{years:300000000},\"advance\"],[{years:-300000000},\"back\"],];for(const [arg,descr] of cases){assert.throws(RangeError,()=>instance.add(arg),`${descr} put the result out of range`);}x;" = false := by kernel_rfl

end JsProof.Test262.TemporalLargeShift.Examples

#print axioms JsProof.Objects.Temporal.LargeShift.impossible
#print axioms JsProof.Objects.Temporal.LargeShift.outside
#print axioms JsProof.Objects.Temporal.LargeShift.failed

#print axioms JsProof.Test262.TemporalLargeShift.Visible.keep
#print axioms JsProof.Test262.TemporalLargeShift.createRow
#print axioms JsProof.Test262.TemporalLargeShift.Staged.keep
#print axioms JsProof.Test262.TemporalLargeShift.createTable
#print axioms JsProof.Test262.TemporalLargeShift.Context.keep
#print axioms JsProof.Test262.TemporalLargeShift.invoke
#print axioms JsProof.Test262.TemporalLargeShift.unpack
#print axioms JsProof.Test262.TemporalLargeShift.walk
#print axioms JsProof.Test262.TemporalLargeShift.checked
#print axioms JsProof.Test262.TemporalLargeShift.verified
#print axioms JsProof.Test262.TemporalLargeShift.realized
#print axioms JsProof.Test262.TemporalLargeShift.prove
