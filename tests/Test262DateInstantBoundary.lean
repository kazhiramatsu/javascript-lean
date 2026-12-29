import Test262DateInstant
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateInstant.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateInstant.lexAll s | return false
  return (DateInstant.parse ts).isSome

theorem excluded_bad_separator : admitted r#"assert.sameValue(new Date(3__4).toTemporalInstant().epochNanoseconds, 34000000n, "epoch");
"# = false := by kernel_rfl
theorem excluded_trailing : admitted r#"assert.sameValue(new Date(12).toTemporalInstant().epochNanoseconds, 12000000_n, "epoch");
"# = false := by kernel_rfl
theorem excluded_leading : admitted r#"assert.sameValue(new Date(0_2).toTemporalInstant().epochNanoseconds, 2000000n, "epoch");
"# = false := by kernel_rfl
theorem excluded_fractional : admitted r#"assert.sameValue(new Date(2.7).toTemporalInstant().epochNanoseconds, 2000000n, "epoch");
"# = false := by kernel_rfl
theorem excluded_big_input : admitted r#"assert.sameValue(new Date(2n).toTemporalInstant().epochNanoseconds, 2000000n, "epoch");
"# = false := by kernel_rfl
theorem excluded_number_expectation : admitted r#"assert.sameValue(new Date(2).toTemporalInstant().epochNanoseconds, 2000000, "epoch");
"# = false := by kernel_rfl
theorem excluded_receiver : admitted r#"var clock = new Date(NaN);
assert.throws(RangeError, function(){Date.prototype.toTemporalInstant();}, "invalid");
"# = false := by kernel_rfl
theorem excluded_unsafe : admitted r#"assert.sameValue(new Date(9007199254740993).toTemporalInstant().epochNanoseconds, 1n, "epoch");
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateInstant.Boundary.excluded_bad_separator
#print axioms JsProof.Test262.DateInstant.Boundary.excluded_trailing
#print axioms JsProof.Test262.DateInstant.Boundary.excluded_leading
#print axioms JsProof.Test262.DateInstant.Boundary.excluded_fractional
#print axioms JsProof.Test262.DateInstant.Boundary.excluded_big_input
#print axioms JsProof.Test262.DateInstant.Boundary.excluded_number_expectation
#print axioms JsProof.Test262.DateInstant.Boundary.excluded_receiver
#print axioms JsProof.Test262.DateInstant.Boundary.excluded_unsafe

end JsProof.Test262.DateInstant.Boundary
