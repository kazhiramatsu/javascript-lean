import Test262RegExpSplitIsRegExp
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitIsRegExp.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpSplitIsRegExp.lexAll s | none
  let c ← RegExpSplitIsRegExp.parse ts
  return RegExpSplitIsRegExp.check c

theorem before : checked r#"var changed=false;var sep=/p/;Object.defineProperty(sep,Symbol.match,{get(){changed=true;}});sep[Symbol.split]("pqpr");assert.sameValue(changed,false);"# = some false := by kernel_rfl
theorem skip_get : checked r#"var changed=true;var sep=/p/g;Object.defineProperty(sep,Symbol.match,{get(){changed=false;}});sep[Symbol.split]("j");assert.sameValue(changed,true);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpSplitIsRegExp.Wrong.before
#print axioms JsProof.Test262.RegExpSplitIsRegExp.Wrong.skip_get

end JsProof.Test262.RegExpSplitIsRegExp.Wrong
