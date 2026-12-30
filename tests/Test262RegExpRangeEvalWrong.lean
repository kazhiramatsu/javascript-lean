import Test262RegExpRangeEval
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpRangeEval.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpRangeEval.lexAll s | none
  let c ← RegExpRangeEval.parse ts
  return RegExpRangeEval.check c

theorem valid : checked r#"assert.throws(SyntaxError,()=>eval(`/[a-z]/u`));"# = some false := by kernel_rfl
theorem escaped : checked r#"assert.throws(SyntaxError,()=>eval(`/[\\u0030-\\u0039]/u`));"# = some false := by kernel_rfl
theorem point : checked r#"assert.throws(SyntaxError,()=>eval(`/[a-a]/u`));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpRangeEval.Wrong.valid
#print axioms JsProof.Test262.RegExpRangeEval.Wrong.escaped
#print axioms JsProof.Test262.RegExpRangeEval.Wrong.point

end JsProof.Test262.RegExpRangeEval.Wrong
