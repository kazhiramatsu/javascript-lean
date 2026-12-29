import Test262StringCodes
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCodes.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := StringCodes.lexAll s | none
  let c ← StringCodes.parse ts
  return StringCodes.check c

theorem units : checked r#"assert.sameValue(String.fromCharCode(-1.89, 65536, 66), "\uFFFF\u0000B");
"# = some true := by kernel_rfl
theorem codepoints : checked r#"assert.sameValue(String.fromCodePoint(0x10000, 0xd800, -0), "\uD800\uDC00\uD800\u0000");
"# = some true := by kernel_rfl
theorem firstFailure : checked r#"assert.throws(RangeError, function() { String.fromCodePoint(-3, {valueOf: function() { throw new Test262Error(); }}); });
"# = some true := by kernel_rfl
theorem raised : checked r#"assert.throws(Test262Error, function() { String.fromCharCode(65, {valueOf: function() {throw new Test262Error();}}, Symbol()); });
"# = some true := by kernel_rfl
theorem coercion : checked r#"assert.sameValue(String.fromCodePoint({valueOf: function(){return {};}, toString:function(){return '74';}}), "J");
"# = some true := by kernel_rfl
theorem nonNumeric : checked r#"assert.throws(TypeError, function(){String.fromCodePoint(2n, 0.25);});
assert.throws(TypeError, function(){String.fromCharCode(Symbol());});
"# = some true := by kernel_rfl
theorem legacy : checked r#"if (String.fromCharCode(65569, 65) !== "!A") {throw new Test262Error("actual " + String.fromCharCode(65569, 65));}
"# = some true := by kernel_rfl

#print axioms JsProof.Test262.StringCodes.Ordinary.units
#print axioms JsProof.Test262.StringCodes.Ordinary.codepoints
#print axioms JsProof.Test262.StringCodes.Ordinary.firstFailure
#print axioms JsProof.Test262.StringCodes.Ordinary.raised
#print axioms JsProof.Test262.StringCodes.Ordinary.coercion
#print axioms JsProof.Test262.StringCodes.Ordinary.nonNumeric
#print axioms JsProof.Test262.StringCodes.Ordinary.legacy

end JsProof.Test262.StringCodes.Ordinary
