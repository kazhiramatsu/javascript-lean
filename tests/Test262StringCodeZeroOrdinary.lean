import Test262StringCodeZero
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCodeZero.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringCodeZero.lexAll s | none
  let c ← StringCodeZero.parse ts
  return StringCodeZero.check c

theorem cast : checked r#"if (String.fromCharCode(Number("not a digit")).charCodeAt(0) !== +0) {throw new Test262Error("code "+(String.fromCharCode(Number("not a digit")).charCodeAt(0)));}
else if (1 / String.fromCharCode(-65536).charCodeAt(0) !== Number.POSITIVE_INFINITY) {throw new Test262Error("sign");}
"# = some true := by kernel_rfl
theorem special : checked r#"if (String.fromCharCode(Number.NEGATIVE_INFINITY).charCodeAt(0) !== +0) {throw new Test262Error("code "+(String.fromCharCode(Number.NEGATIVE_INFINITY).charCodeAt(0)));}
else if (1 / String.fromCharCode(Number.NaN).charCodeAt(0) !== Number.POSITIVE_INFINITY) {throw new Test262Error("sign");}
"# = some true := by kernel_rfl
theorem negzero : checked r#"if (String.fromCharCode(-0).charCodeAt(0) !== +0) {throw new Test262Error("code "+(String.fromCharCode(-0).charCodeAt(0)));}
else if (1 / String.fromCharCode(-0).charCodeAt(0) !== Number.POSITIVE_INFINITY) {throw new Test262Error("sign");}
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringCodeZero.Ordinary.cast
#print axioms JsProof.Test262.StringCodeZero.Ordinary.special
#print axioms JsProof.Test262.StringCodeZero.Ordinary.negzero

end JsProof.Test262.StringCodeZero.Ordinary
