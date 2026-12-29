import Test262StringCodeZero
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCodeZero.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringCodeZero.lexAll s | none
  let c ← StringCodeZero.parse ts
  return StringCodeZero.check c

theorem wrong_divisor : checked r#"if (String.fromCharCode(0).charCodeAt(0) !== +0) {throw new Test262Error("code "+(String.fromCharCode(0).charCodeAt(0)));}
else if (1 / String.fromCharCode(33).charCodeAt(0) !== Number.POSITIVE_INFINITY) {throw new Test262Error("sign");}
"# = some false := by kernel_rfl
theorem wrong_initial : checked r#"if (String.fromCharCode(13).charCodeAt(0) !== +0) {throw new Test262Error("code "+(String.fromCharCode(13).charCodeAt(0)));}
else if (1 / String.fromCharCode(0).charCodeAt(0) !== Number.POSITIVE_INFINITY) {throw new Test262Error("sign");}
"# = some false := by kernel_rfl
theorem wrong_infinity : checked r#"if (String.fromCharCode(0).charCodeAt(0) !== +0) {throw new Test262Error("code "+(String.fromCharCode(0).charCodeAt(0)));}
else if (1 / String.fromCharCode(-0).charCodeAt(0) !== Number.NEGATIVE_INFINITY) {throw new Test262Error("sign");}
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringCodeZero.Wrong.wrong_divisor
#print axioms JsProof.Test262.StringCodeZero.Wrong.wrong_initial
#print axioms JsProof.Test262.StringCodeZero.Wrong.wrong_infinity

end JsProof.Test262.StringCodeZero.Wrong
