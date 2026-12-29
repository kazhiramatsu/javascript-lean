import Test262DateForward
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateForward.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := DateForward.lexAll s | none
  let c ← DateForward.parse ts
  return DateForward.check c

theorem six_fields : checked r#"function stamp(y,m,d,h,n,s,t){ return new Date(y,m,d,h,n,s,t).valueOf(); }
var actual;
actual=stamp(2020,3,4,5,6,7); assert.sameValue(actual, NaN, 'missing milliseconds');
"# = some true := by kernel_rfl
theorem shared_binding : checked r#"function stamp(y,m,d,h,n,s,t){ return new Date(y,m,d,h,n,s,t).valueOf(); }
var actual;
actual=stamp(2020,3,4,5,6,7); assert.sameValue(actual, NaN, 'missing milliseconds');
actual=stamp(2005,10); assert.sameValue(actual, NaN, 'missing milliseconds');
"# = some true := by kernel_rfl
theorem one_field : checked r#"function stamp(y,m,d,h,n,s,t){ return new Date(y,m,d,h,n,s,t).valueOf(); }
var actual;
actual=stamp(2000); assert.sameValue(actual, NaN, 'missing milliseconds');
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.DateForward.Ordinary.six_fields
#print axioms JsProof.Test262.DateForward.Ordinary.shared_binding
#print axioms JsProof.Test262.DateForward.Ordinary.one_field

end JsProof.Test262.DateForward.Ordinary
