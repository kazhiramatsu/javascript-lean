import Test262DateStatics
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DateStatics.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DateStatics.lexAll s | return false
  return (DateStatics.parse ts).isSome

theorem excluded_arbitrary : admitted r#"assert(!Date.hasOwnProperty("custom"));
"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"var Date;
assert.sameValue(typeof Date.now(), "number");
"# = false := by kernel_rfl
theorem excluded_argument : admitted r#"assert.sameValue(typeof Date.now(5), "number");
"# = false := by kernel_rfl
theorem excluded_method : admitted r#"assert(Object.prototype.isPrototypeOf(Date));
"# = false := by kernel_rfl
theorem excluded_computed : admitted r#"assert(Date['hasOwnProperty']("prototype"));
"# = false := by kernel_rfl

#print axioms JsProof.Test262.DateStatics.Boundary.excluded_arbitrary
#print axioms JsProof.Test262.DateStatics.Boundary.excluded_shadow
#print axioms JsProof.Test262.DateStatics.Boundary.excluded_argument
#print axioms JsProof.Test262.DateStatics.Boundary.excluded_method
#print axioms JsProof.Test262.DateStatics.Boundary.excluded_computed

end JsProof.Test262.DateStatics.Boundary
