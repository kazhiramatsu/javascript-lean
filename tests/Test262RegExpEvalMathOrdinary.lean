import Test262RegExpEvalMath
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpEvalMath.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpEvalMath.lexAll s | none
  let c ← RegExpEvalMath.parse ts
  return RegExpEvalMath.check c

theorem callee : checked r#"var __re = new RegExp(Math, eval("'i'"));
assert.sameValue(__re.ignoreCase, true);"# = some true := by kernel_rfl
theorem plain : checked r#"var __re = new RegExp(Math, eval("\"\""));
assert.sameValue(__re.lastIndex, 0);"# = some true := by kernel_rfl
theorem type_of : checked r#"var __re = new RegExp(Math, eval("\"y\""));
assert.notSameValue(typeof __re.source, "symbol");"# = some true := by kernel_rfl
theorem all_fields : checked r#"var __re = new RegExp(Math, eval("'gi'"));
assert.sameValue(__re.ignoreCase, true);
assert.sameValue(__re.multiline, false);
assert.sameValue(__re.global, true);
assert.sameValue(__re.lastIndex, 0);
assert.notSameValue(typeof __re.source, "symbol");"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpEvalMath.Ordinary.callee
#print axioms JsProof.Test262.RegExpEvalMath.Ordinary.plain
#print axioms JsProof.Test262.RegExpEvalMath.Ordinary.type_of
#print axioms JsProof.Test262.RegExpEvalMath.Ordinary.all_fields

end JsProof.Test262.RegExpEvalMath.Ordinary
