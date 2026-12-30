import Test262DateInvalidISO
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateInvalidISO.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DateInvalidISO.lexAll s | none
  let c ← DateInvalidISO.parse ts
  return DateInvalidISO.check c

theorem wrong_kind : checked r#"function throwsRangeError(t) {
  var date = new Date();
  date.setTime(t);
  assert.throws(TypeError,function(){ date.toISOString(); });
}
throwsRangeError(-NaN);
"# = some false := by kernel_rfl
theorem exact_limit : checked r#"function throwsRangeError(t) {
  var date = new Date();
  date.setTime(t);
  assert.throws(RangeError,function(){ date.toISOString(); });
}
throwsRangeError(8640000000000000);
"# = some false := by kernel_rfl
theorem negative_zero : checked r#"function throwsRangeError(t) {
  var date = new Date();
  date.setTime(t);
  assert.throws(RangeError,function(){ date.toISOString(); });
}
throwsRangeError(-0);
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DateInvalidISO.Wrong.wrong_kind
#print axioms JsProof.Test262.DateInvalidISO.Wrong.exact_limit
#print axioms JsProof.Test262.DateInvalidISO.Wrong.negative_zero

end JsProof.Test262.DateInvalidISO.Wrong
