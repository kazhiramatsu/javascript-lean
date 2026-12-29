import Test262DatePrecision
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DatePrecision.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DatePrecision.lexAll s | return false
  return (DatePrecision.parse ts).isSome

theorem excluded_danger : admitted r#"assert.sameValue(Date.UTC(1970,0,1,0100600000000,1,1,-362160000000000000), 61056);
"# = false := by kernel_rfl
theorem excluded_unbounded : admitted r#"assert.sameValue(Date.UTC(1970,0,1,100000000000000000000,1,1,-362160000000000000), 61056);
"# = false := by kernel_rfl
theorem excluded_clock : admitted r#"var stamp=new Date(); assert.notSameValue(stamp.valueOf(), -0);
"# = false := by kernel_rfl
theorem excluded_alias : admitted r#"const when=new Date(1998,1,200000000001); assert.sameValue(other.getTime(), NaN); assert.sameValue(when.valueOf(), NaN);
"# = false := by kernel_rfl
theorem excluded_effect : admitted r#"const when=new Date(1998,1,200000000001); assert.sameValue(when.getTime(), NaN); assert.sameValue(when.setTime(0), NaN);
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Date=new Date(-0); assert.notSameValue(Date.valueOf(), -0);
"# = false := by kernel_rfl
theorem excluded_sci : admitted r#"assert.sameValue(Date.UTC(1.97e3,0,1,100600000000,1,1,-362160000000000000), 61056);
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DatePrecision.Boundary.excluded_danger
#print axioms JsProof.Test262.DatePrecision.Boundary.excluded_unbounded
#print axioms JsProof.Test262.DatePrecision.Boundary.excluded_clock
#print axioms JsProof.Test262.DatePrecision.Boundary.excluded_alias
#print axioms JsProof.Test262.DatePrecision.Boundary.excluded_effect
#print axioms JsProof.Test262.DatePrecision.Boundary.excluded_shadow
#print axioms JsProof.Test262.DatePrecision.Boundary.excluded_sci

end JsProof.Test262.DatePrecision.Boundary
