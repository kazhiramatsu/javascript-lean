import Test262DynamicFormals
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DynamicFormals.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := DynamicFormals.lexAll s | none
  let c ← DynamicFormals.parse ts
  return DynamicFormals.check c

theorem wrong_caller : checked r#"assert.throws(SyntaxError,function(){Function("eval","return;");});"# = some false := by kernel_rfl
theorem wrong_binding : checked r#"assert.throws(SyntaxError,function(){new Function("a","b","'use strict';return a;");});"# = some false := by kernel_rfl
theorem wrong_duplicate : checked r#"assert.throws(SyntaxError,function(){Function("p","p","return p;");});"# = some false := by kernel_rfl

#print axioms JsProof.Test262.DynamicFormals.Wrong.wrong_caller
#print axioms JsProof.Test262.DynamicFormals.Wrong.wrong_binding
#print axioms JsProof.Test262.DynamicFormals.Wrong.wrong_duplicate

end JsProof.Test262.DynamicFormals.Wrong
