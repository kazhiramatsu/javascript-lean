import Test262StringCodeZero
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCodeZero.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := StringCodeZero.lexAll s | return false
  return (StringCodeZero.parse ts).isSome

theorem excluded_division : admitted r#"if (String.fromCharCode(0).charCodeAt(0) !== +0) {throw new Test262Error("code "+(String.fromCharCode(0).charCodeAt(0)));}
else if (2 / String.fromCharCode(-0).charCodeAt(0) !== Number.POSITIVE_INFINITY) {throw new Test262Error("sign");}
"# = false := by kernel_rfl
theorem excluded_index : admitted r#"if (String.fromCharCode(0).charCodeAt(1) !== +0) {throw new Test262Error("code "+(String.fromCharCode(0).charCodeAt(0)));}
else if (1 / String.fromCharCode(0).charCodeAt(0) !== Number.POSITIVE_INFINITY) {throw new Test262Error("sign");}
"# = false := by kernel_rfl
theorem excluded_punctuation : admitted r#"if (String.fromCharCode(1).charCodeAt(0) ! == +0) {throw new Test262Error("code "+(String.fromCharCode(1).charCodeAt(0)));}
else if (1 / String.fromCharCode(1).charCodeAt(0) !== Number.POSITIVE_INFINITY) {throw new Test262Error("sign");}
"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"if (String.fromCharCode(0).charCodeAt(0) !== +0) {throw
new Test262Error("code "+(String.fromCharCode(0).charCodeAt(0)));}
else if (1 / String.fromCharCode(0).charCodeAt(0) !== Number.POSITIVE_INFINITY) {throw new Test262Error("sign");}
"# = false := by kernel_rfl
theorem excluded_extra : admitted r#"if (String.fromCharCode(0).charCodeAt(0) !== +0) {throw new Test262Error("code "+(String.fromCharCode(0).charCodeAt(0)));}
else if (1 / String.fromCharCode(0).charCodeAt(0) !== Number.POSITIVE_INFINITY) {throw new Test262Error("sign");}
x();
"# = false := by kernel_rfl

#print axioms JsProof.Test262.StringCodeZero.Boundary.excluded_division
#print axioms JsProof.Test262.StringCodeZero.Boundary.excluded_index
#print axioms JsProof.Test262.StringCodeZero.Boundary.excluded_punctuation
#print axioms JsProof.Test262.StringCodeZero.Boundary.excluded_restricted
#print axioms JsProof.Test262.StringCodeZero.Boundary.excluded_extra

end JsProof.Test262.StringCodeZero.Boundary
