import Test262RegExpEvalMath
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpEvalMath.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpEvalMath.lexAll s | none
  let c ← RegExpEvalMath.parse ts
  return RegExpEvalMath.check c

theorem missing : checked r#"var __re = new RegExp(Math, eval("\"m\""));
assert.sameValue(__re.ignoreCase, true);"# = some false := by kernel_rfl
theorem index : checked r#"var __re = new RegExp(Math, eval("'g'"));
assert.sameValue(__re.lastIndex, 1);"# = some false := by kernel_rfl
theorem type_name : checked r#"var __re = new RegExp(Math, eval("\"i\""));
assert.notSameValue(typeof __re.source, "string");"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpEvalMath.Wrong.missing
#print axioms JsProof.Test262.RegExpEvalMath.Wrong.index
#print axioms JsProof.Test262.RegExpEvalMath.Wrong.type_name

end JsProof.Test262.RegExpEvalMath.Wrong
