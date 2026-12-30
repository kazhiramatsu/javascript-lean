import Test262RegExpEvalInvalid
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpEvalInvalid.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpEvalInvalid.lexAll s | none
  let c ← RegExpEvalInvalid.parse ts
  return RegExpEvalInvalid.check c

theorem unknown : checked r#"try { throw new Test262Error("unexpected" + (new RegExp("", eval("\"q\"")))); } catch (err) { assert.sameValue(err instanceof SyntaxError, true); }"# = some true := by kernel_rfl
theorem repeated : checked r#"try { throw new Test262Error("unexpected" + (new RegExp("", eval("'gg'")))); } catch (err) { assert.sameValue(err instanceof SyntaxError, true); }"# = some true := by kernel_rfl
theorem incompatible : checked r#"try { throw new Test262Error("unexpected" + (new RegExp("", eval("\"uv\"")))); } catch (err) { assert.sameValue(err instanceof SyntaxError, true); }"# = some true := by kernel_rfl
theorem escaped : checked r#"try { throw new Test262Error("unexpected" + (new RegExp("", eval("\"\\u0072\"")))); } catch (err) { assert.sameValue(err instanceof SyntaxError, true); }"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpEvalInvalid.Ordinary.unknown
#print axioms JsProof.Test262.RegExpEvalInvalid.Ordinary.repeated
#print axioms JsProof.Test262.RegExpEvalInvalid.Ordinary.incompatible
#print axioms JsProof.Test262.RegExpEvalInvalid.Ordinary.escaped

end JsProof.Test262.RegExpEvalInvalid.Ordinary
