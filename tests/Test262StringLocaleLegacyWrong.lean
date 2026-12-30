import Test262StringLocaleLegacy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLocaleLegacy.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringLocaleLegacy.lexAll s | none
  let c ← StringLocaleLegacy.parse ts
  return StringLocaleLegacy.check c

theorem case_sensitive : checked r#"if ("AB".toLocaleLowerCase() !== "AB") { throw new Test262Error('check'); }"# = some false := by kernel_rfl
theorem strict_object : checked r#"if ("Hello, WoRlD!".toLocaleUpperCase() !== new String("HELLO, WORLD!")) { throw new Test262Error('check'); }"# = some false := by kernel_rfl
theorem nil_sign : checked r#"Number.prototype.toLocaleUpperCase = String.prototype.toLocaleUpperCase;
if (NaN.toLocaleUpperCase() !== "NaN") { throw new Test262Error('check'); }"# = some false := by kernel_rfl
theorem later : checked r#"if ("AB".toLocaleLowerCase() !== "ab") { throw new Test262Error('check'); }
if ("true".toLocaleUpperCase() === "TRUE") { throw new Test262Error('check'); }"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringLocaleLegacy.Wrong.case_sensitive
#print axioms JsProof.Test262.StringLocaleLegacy.Wrong.strict_object
#print axioms JsProof.Test262.StringLocaleLegacy.Wrong.nil_sign
#print axioms JsProof.Test262.StringLocaleLegacy.Wrong.later

end JsProof.Test262.StringLocaleLegacy.Wrong
