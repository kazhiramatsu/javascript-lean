import Test262RegExpReparse
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpReparse.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpReparse.lexAll s | none
  let c ← RegExpReparse.parse ts
  return RegExpReparse.check c

theorem wrong_kind : checked r#"assert.throws(TypeError,()=>new RegExp(/\-/ig,"u"));"# = some false := by kernel_rfl
theorem allowed : checked r#"assert.throws(SyntaxError,()=>new RegExp(/\+/y,"u"));"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpReparse.Wrong.wrong_kind
#print axioms JsProof.Test262.RegExpReparse.Wrong.allowed

end JsProof.Test262.RegExpReparse.Wrong
