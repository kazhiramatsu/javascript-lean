import Test262StringLocaleLegacy
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringLocaleLegacy.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringLocaleLegacy.lexAll s | none
  let c ← StringLocaleLegacy.parse ts
  return StringLocaleLegacy.check c

theorem same_text : checked r#"if ("AB".toLocaleLowerCase() !== "ab") { throw new Test262Error('check'); }"# = some true := by kernel_rfl
theorem different_direction : checked r#"if ("true".toLocaleUpperCase() !== "TRUE") { throw new Test262Error('check'); }"# = some true := by kernel_rfl
theorem new_wrapper : checked r#"if ("Hello, WoRlD!".toLocaleLowerCase() === new String("hello, world!")) { throw new Test262Error('check'); }"# = some true := by kernel_rfl
theorem boxed_bool : checked r#"var subject = new Object(true);
subject.toLocaleUpperCase = String.prototype.toLocaleUpperCase;
if (subject.toLocaleUpperCase() !== "TRUE") { throw new Test262Error('check'); }"# = some true := by kernel_rfl
theorem inherited : checked r#"Number.prototype.toLocaleLowerCase = String.prototype.toLocaleLowerCase;
if (Infinity.toLocaleLowerCase() !== "infinity") { throw new Test262Error('check'); }"# = some true := by kernel_rfl
theorem call_site : checked r#"var cell = { toString: function(){ return "AB"; } };
cell.toLocaleLowerCase = String.prototype.toLocaleLowerCase;
if (cell.toLocaleLowerCase() !== "ab") { throw new Test262Error('check'); }"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringLocaleLegacy.Ordinary.same_text
#print axioms JsProof.Test262.StringLocaleLegacy.Ordinary.different_direction
#print axioms JsProof.Test262.StringLocaleLegacy.Ordinary.new_wrapper
#print axioms JsProof.Test262.StringLocaleLegacy.Ordinary.boxed_bool
#print axioms JsProof.Test262.StringLocaleLegacy.Ordinary.inherited
#print axioms JsProof.Test262.StringLocaleLegacy.Ordinary.call_site

end JsProof.Test262.StringLocaleLegacy.Ordinary
