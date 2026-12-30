import Test262DateInvalidISO
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateInvalidISO.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateInvalidISO.lexAll s | return false
  return (DateInvalidISO.parse ts).isSome

theorem excluded_no_argument : admitted r#"function throwsRangeError(t) {
  var date = new Date();
  date.setTime();
  assert.throws(RangeError,function(){ date.toISOString(); });
}
throwsRangeError(-NaN);
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function throwsRangeError(t) {
  var t = new Date();
  date.setTime(t);
  assert.throws(RangeError,function(){ date.toISOString(); });
}
throwsRangeError(-NaN);
"# = false := by kernel_rfl
theorem excluded_wrong_receiver : admitted r#"function throwsRangeError(t) {
  var date = new Date();
  date.setTime(t);
  assert.throws(RangeError,function(){ this.toISOString(); });
}
throwsRangeError(-NaN);
"# = false := by kernel_rfl
theorem excluded_late_write : admitted r#"function throwsRangeError(t) {
  var date = new Date();
  date.setTime(t);
  assert.throws(RangeError,function(){ date.setTime(1); date.toISOString(); });
}
throwsRangeError(-NaN);
"# = false := by kernel_rfl
theorem excluded_extra_input : admitted r#"function throwsRangeError(t) {
  var date = new Date();
  date.setTime(t);
  assert.throws(RangeError,function(){ date.toISOString(); });
}
throwsRangeError(NaN,t);
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateInvalidISO.Boundary.excluded_no_argument
#print axioms JsProof.Test262.DateInvalidISO.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateInvalidISO.Boundary.excluded_wrong_receiver
#print axioms JsProof.Test262.DateInvalidISO.Boundary.excluded_late_write
#print axioms JsProof.Test262.DateInvalidISO.Boundary.excluded_extra_input

end JsProof.Test262.DateInvalidISO.Boundary
