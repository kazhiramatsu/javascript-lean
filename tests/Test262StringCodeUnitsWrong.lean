import Test262StringCodeUnits
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCodeUnits.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringCodeUnits.lexAll s | none
  let c ← StringCodeUnits.parse ts
  return StringCodeUnits.check c

theorem bad_sign : checked r#"if (String.fromCharCode(-3).charCodeAt(0) !== -3) {throw new Test262Error("unit " + (String.fromCharCode(-3).charCodeAt(0)));}
"# = some false := by kernel_rfl
theorem bad_offset : checked r#"if (String.fromCharCode(4, 8).charCodeAt(1) !== 4) {throw new Test262Error("unit " + (String.fromCharCode(4, 8).charCodeAt(1)));}
"# = some false := by kernel_rfl
theorem bad_nan : checked r#"if (String.fromCharCode(65).charCodeAt(2) !== NaN) {throw new Test262Error("unit " + (String.fromCharCode(65).charCodeAt(2)));}
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringCodeUnits.Wrong.bad_sign
#print axioms JsProof.Test262.StringCodeUnits.Wrong.bad_offset
#print axioms JsProof.Test262.StringCodeUnits.Wrong.bad_nan

end JsProof.Test262.StringCodeUnits.Wrong
