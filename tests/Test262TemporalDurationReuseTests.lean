import Test262TemporalDurationReuse
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.TemporalDurationReuse.Examples
open Objects.Temporal

def accepts (s : String) := ((lexAll s).toOption.bind parse).any check

example : exponent '9' ['e','2'] = some (900,[]) := by kernel_rfl
example : accepts "const ys={years:3,minutes:4,};const ds={days:2};const old=new Temporal.Duration(2,0,0,1);TemporalHelpers.assertDuration(old.with(ys),3,0,0,1,0,4,0,0,0,0,'ys');TemporalHelpers.assertDuration(old.with(ds),2,0,0,2,0,0,0,0,0,0);const next=new Temporal.Duration(10e5);TemporalHelpers.assertDuration(next.with(ds),1000000,0,0,2,0,0,0,0,0,0);" = true := by kernel_rfl
example : accepts "const ys={years:3,minutes:4,};const ds={days:2};const old=new Temporal.Duration(2,0,0,1);TemporalHelpers.assertDuration(old.with(ds),2,0,0,2,0,0,0,0,0,0);TemporalHelpers.assertDuration(old.with(ys),3,0,0,1,0,4,0,0,0,0,'ys');" = true := by kernel_rfl
example : accepts "const ys={years:3,minutes:4,};const ds={days:2};const old=new Temporal.Duration(2,0,0,1);TemporalHelpers.assertDuration(old.with(ds),2,0,0,2,0,0,0,0,0,0);TemporalHelpers.assertDuration(old.with(ds),2,0,0,2,0,0,0,0,0,0);" = true := by kernel_rfl
example : accepts "const bags={seconds:-6,minutes:-1,years:0};const v=new Temporal.Duration(1e+3);TemporalHelpers.assertDuration(v.with(bags),0,0,0,0,0,-1,-6,0,0,0);" = true := by kernel_rfl
example : accepts "const bags={seconds:-6,minutes:-1,years:0};const v=new Temporal.Duration(95E0);TemporalHelpers.assertDuration(v.with(bags),0,0,0,0,0,-1,-6,0,0,0);" = true := by kernel_rfl
example : accepts "const ys={years:3,minutes:4,};const ds={days:7,days:2};const old=new Temporal.Duration(2,0,0,1);TemporalHelpers.assertDuration(old.with(ds),2,0,0,2,0,0,0,0,0,0);" = true := by kernel_rfl
example : accepts "const ys={years:3,minutes:4,};const ds={days:2};const old=new Temporal.Duration(2,0,0,1);TemporalHelpers.assertDuration(old.with(ds),3,0,0,1,0,4,0,0,0,0,'ys');" = false := by kernel_rfl
example : accepts "const ys={years:3,minutes:4,};const ds={days:2};const old=new Temporal.Duration(2,0,0,1);TemporalHelpers.assertDuration(old.with(ys),3,0,0,1,0,4,0,0,0,0,'ys');TemporalHelpers.assertDuration(old.with(ds),3,0,0,2,0,0,0,0,0,0);" = false := by kernel_rfl
example : accepts "const ys={years:3,minutes:4,};const ds={days:2};const old=new Temporal.Duration(2,0,0,1);TemporalHelpers.assertDuration(next.with(ys),3,0,0,1,0,4,0,0,0,0,'ys');" = false := by kernel_rfl
example : accepts "const ys={years:3,minutes:4,};const ds={days:2};const old=new Temporal.Duration(2,0,0,1);TemporalHelpers.assertDuration(old.with(ys),3,0,0,1,0,4,0,0,0,0,'ys');const next=new Temporal.Duration(10e5);TemporalHelpers.assertDuration(next.with(ds),100000,0,0,2,0,0,0,0,0,0);" = false := by kernel_rfl
example : accepts "const ys={years:3,minutes:4,};const ds={days:2};const old=new Temporal.Duration(2,0,0,1);TemporalHelpers.assertDuration(old.with(ys),3,0,0,1,0,4,0,0,0,0,'ys');const old=new Temporal.Duration(10e5);TemporalHelpers.assertDuration(next.with(ds),1000000,0,0,2,0,0,0,0,0,0);" = false := by kernel_rfl
example : accepts "const ys={years:3,minutes:4,};const ds={days:2};const old=new Temporal.Duration(2,0,0,1);TemporalHelpers.assertDuration(old.with(noSuchName),3,0,0,1,0,4,0,0,0,0,'ys');" = false := by kernel_rfl
example : accepts "const bags={seconds:-6,minutes:-1,years:undefined};const v=new Temporal.Duration(1e+3);TemporalHelpers.assertDuration(v.with(bags),0,0,0,0,0,-1,-6,0,0,0);" = false := by kernel_rfl
example : accepts "const ys={years:3,minutes:4,};const ds={days:2};const ys=new Temporal.Duration(2,0,0,1);TemporalHelpers.assertDuration(old.with(ys),3,0,0,1,0,4,0,0,0,0,'ys');" = false := by kernel_rfl
example : accepts "const TemporalHelpers={years:3,minutes:4,};const ds={days:2};const old=new Temporal.Duration(2,0,0,1);TemporalHelpers.assertDuration(old.with(ys),3,0,0,1,0,4,0,0,0,0,'ys');" = false := by kernel_rfl
example : accepts "const ys={years:3,minutes:4,};const ds={days:2};const old=new Temporal.PlainTime(2,0,0,1);TemporalHelpers.assertDuration(old.with(ys),3,0,0,1,0,4,0,0,0,0,'ys');" = false := by kernel_rfl
example : accepts "const bags={seconds:-6,minutes:-1,years:0};const v=new Temporal.Duration(09e3);TemporalHelpers.assertDuration(v.with(bags),0,0,0,0,0,-1,-6,0,0,0);" = false := by kernel_rfl
example : accepts "const bags={seconds:-6,minutes:-1,years:0};const v=new Temporal.Duration(9e-3);TemporalHelpers.assertDuration(v.with(bags),0,0,0,0,0,-1,-6,0,0,0);" = false := by kernel_rfl
example : accepts "const bags={seconds:-6,minutes:-1,years:0};const v=new Temporal.Duration(5e);TemporalHelpers.assertDuration(v.with(bags),0,0,0,0,0,-1,-6,0,0,0);" = false := by kernel_rfl
example : accepts "const bags={seconds:-6,minutes:-1,years:0};const v=new Temporal.Duration(33e15);TemporalHelpers.assertDuration(v.with(bags),0,0,0,0,0,-1,-6,0,0,0);" = false := by kernel_rfl
example : accepts "const bags={seconds:-6,minutes:-1,years:0};const v=new Temporal.Duration(3e6x);TemporalHelpers.assertDuration(v.with(bags),0,0,0,0,0,-1,-6,0,0,0);" = false := by kernel_rfl
example : accepts "const bags={seconds:-6,minutes:-1,years:0};const v=new Temporal.Duration(1e+3);TemporalHelpers.assertDuration(v.with(bags),0,0,0,0,0,-1,-6,0,0,0);extra;" = false := by kernel_rfl
example : accepts "const ys={years:3,minutes:4,};const ds={days:2};const old=new Temporal.Duration(2,0,0,1);TemporalHelpers.assertDuration(old.with(ds),2,0,0,2,0,0,0,0,0,0);const next=new Temporal.Duration(10e5);TemporalHelpers.assertDuration(next.with(ys),1000000,0,0,2,0,0,0,0,0,0);" = false := by kernel_rfl

end JsProof.Test262.TemporalDurationReuse.Examples

#print axioms JsProof.Test262.TemporalDurationReuse.stored
#print axioms JsProof.Test262.TemporalDurationReuse.apart
#print axioms JsProof.Test262.TemporalDurationReuse.borrow
#print axioms JsProof.Test262.TemporalDurationReuse.distinct
#print axioms JsProof.Test262.TemporalDurationReuse.Available.more
#print axioms JsProof.Test262.TemporalDurationReuse.install
#print axioms JsProof.Test262.TemporalDurationReuse.one
#print axioms JsProof.Test262.TemporalDurationReuse.calls
#print axioms JsProof.Test262.TemporalDurationReuse.construct
#print axioms JsProof.Test262.TemporalDurationReuse.blocks
#print axioms JsProof.Test262.TemporalDurationReuse.exactDefs
#print axioms JsProof.Test262.TemporalDurationReuse.verified
#print axioms JsProof.Test262.TemporalDurationReuse.realized
#print axioms JsProof.Test262.TemporalDurationReuse.exactExponent

#print axioms JsProof.Test262.TemporalDurationReuse.prove
