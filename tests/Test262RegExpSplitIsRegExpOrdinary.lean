import Test262RegExpSplitIsRegExp
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpSplitIsRegExp.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpSplitIsRegExp.lexAll s | none
  let c ← RegExpSplitIsRegExp.parse ts
  return RegExpSplitIsRegExp.check c

theorem rise : checked r#"var changed=false;var sep=/p/;Object.defineProperty(sep,Symbol.match,{get(){changed=true;}});sep[Symbol.split]("pqpr");assert.sameValue(changed,true);"# = some true := by kernel_rfl
theorem fall : checked r#"var changed=true;var sep=/p/g;Object.defineProperty(sep,Symbol.match,{get(){changed=false;}});sep[Symbol.split]("pqpr");assert.sameValue(changed,false);"# = some true := by kernel_rfl
theorem empty_input : checked r#"var changed=true;var sep=/p/;Object.defineProperty(sep,Symbol.match,{get(){changed=false;}});sep[Symbol.split]("");assert.sameValue(changed,false);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpSplitIsRegExp.Ordinary.rise
#print axioms JsProof.Test262.RegExpSplitIsRegExp.Ordinary.fall
#print axioms JsProof.Test262.RegExpSplitIsRegExp.Ordinary.empty_input

end JsProof.Test262.RegExpSplitIsRegExp.Ordinary
