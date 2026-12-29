import Test262DateForward
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateForward.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateForward.lexAll s | none
  let c ← DateForward.parse ts
  return DateForward.check c

theorem wrong_stamp : checked r#"function stamp(y,m,d,h,n,s,t){ return new Date(y,m,d,h,n,s,t).valueOf(); }
var actual;
actual=stamp(2020,3,4,5,6,7); assert.sameValue(actual, 0, 'missing milliseconds');
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateForward.Wrong.wrong_stamp

end JsProof.Test262.DateForward.Wrong
