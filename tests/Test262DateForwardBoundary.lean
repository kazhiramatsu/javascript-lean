import Test262DateForward
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateForward.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateForward.lexAll s | return false
  return (DateForward.parse ts).isSome

theorem excluded_line_return : admitted r#"function stamp(y,m,d,h,n,s,t){ return
new Date(y,m,d,h,n,s,t).valueOf(); }
var actual;
actual=stamp(2020,3,4,5,6,7); assert.sameValue(actual, NaN, 'missing milliseconds');
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function stamp(y,m,d,h,n,s,t){ return new Date(y,m,d,h,n,s,t).valueOf(); }
var Date;
Date=stamp(2020,3,4,5,6,7); assert.sameValue(Date, NaN, 'missing milliseconds');
"# = false := by kernel_rfl
theorem excluded_missing_actual : admitted r#"function stamp(y,m,d,h,n,s,t){ return new Date(y,m,d,h,n,s).valueOf(); }
var actual;
actual=stamp(2020,3,4,5,6,7); assert.sameValue(actual, NaN, 'missing milliseconds');
"# = false := by kernel_rfl
theorem excluded_reordered : admitted r#"function stamp(y,m,d,h,n,s,t){ return new Date(y,m,d,h,n,t,s).valueOf(); }
var actual;
actual=stamp(2020,3,4,5,6,7); assert.sameValue(actual, NaN, 'missing milliseconds');
"# = false := by kernel_rfl
theorem excluded_repeat : admitted r#"function stamp(y,m,d,h,n,s,s){ return new Date(y,m,d,h,n,s,s).valueOf(); }
var actual;
actual=stamp(2020,3,4,5,6,7); assert.sameValue(actual, NaN, 'missing milliseconds');
"# = false := by kernel_rfl
theorem excluded_complete : admitted r#"function stamp(y,m,d,h,n,s,t){ return new Date(y,m,d,h,n,s,t).valueOf(); }
var actual;
actual=stamp(2020,3,4,5,6,7,8); assert.sameValue(actual, NaN, 'missing milliseconds');
"# = false := by kernel_rfl
theorem excluded_binding : admitted r#"function stamp(y,m,d,h,n,s,t){ return new Date(y,m,d,h,n,s,t).valueOf(); }
var actual;
actual=stamp(2020,3,4,5,6,7); assert.sameValue(stamp, NaN, 'missing milliseconds');
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateForward.Boundary.excluded_line_return
#print axioms JsProof.Test262.DateForward.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateForward.Boundary.excluded_missing_actual
#print axioms JsProof.Test262.DateForward.Boundary.excluded_reordered
#print axioms JsProof.Test262.DateForward.Boundary.excluded_repeat
#print axioms JsProof.Test262.DateForward.Boundary.excluded_complete
#print axioms JsProof.Test262.DateForward.Boundary.excluded_binding

end JsProof.Test262.DateForward.Boundary
