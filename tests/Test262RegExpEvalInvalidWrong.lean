import Test262RegExpEvalInvalid
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpEvalInvalid.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpEvalInvalid.lexAll s | none
  let c ← RegExpEvalInvalid.parse ts
  return RegExpEvalInvalid.check c

theorem valid : checked r#"try { throw new Test262Error("unexpected" + (new RegExp("", eval("\"g\"")))); } catch (err) { assert.sameValue(err instanceof SyntaxError, true); }"# = some false := by kernel_rfl
theorem none : checked r#"try { throw new Test262Error("unexpected" + (new RegExp("", eval("''")))); } catch (err) { assert.sameValue(err instanceof SyntaxError, true); }"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpEvalInvalid.Wrong.valid
#print axioms JsProof.Test262.RegExpEvalInvalid.Wrong.none

end JsProof.Test262.RegExpEvalInvalid.Wrong
