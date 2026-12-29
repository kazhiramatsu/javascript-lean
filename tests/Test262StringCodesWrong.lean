import Test262StringCodes
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringCodes.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := StringCodes.lexAll s | none
  let c ← StringCodes.parse ts
  return StringCodes.check c

theorem bad_order : checked r#"assert.throws(Test262Error, function(){String.fromCodePoint(-1, {valueOf:function(){throw new Test262Error();}});});
"# = some false := by kernel_rfl
theorem bad_class : checked r#"assert.throws(RangeError, function(){String.fromCodePoint(Symbol());});
"# = some false := by kernel_rfl
theorem bad_surrogate : checked r#"assert.sameValue(String.fromCharCode(0x1F4A0), "\uD83D\uDCA0");
"# = some false := by kernel_rfl
theorem bad_join : checked r#"assert.sameValue(String.fromCodePoint(67,68),"DC");
"# = some false := by kernel_rfl

#print axioms JsProof.Test262.StringCodes.Wrong.bad_order
#print axioms JsProof.Test262.StringCodes.Wrong.bad_class
#print axioms JsProof.Test262.StringCodes.Wrong.bad_surrogate
#print axioms JsProof.Test262.StringCodes.Wrong.bad_join

end JsProof.Test262.StringCodes.Wrong
