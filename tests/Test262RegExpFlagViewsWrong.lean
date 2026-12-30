import Test262RegExpFlagViews
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFlagViews.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpFlagViews.lexAll s | none
  let c ← RegExpFlagViews.parse ts
  return RegExpFlagViews.check c

theorem alphabetic : checked r#"assert.sameValue(show(new Proxy({},{get(){return true;}})),"dgimsuy");function show(arg){return Object.getOwnPropertyDescriptor(RegExp.prototype,"flags").get.call(arg);}"# = some false := by kernel_rfl
theorem prototype : checked r#"assert.sameValue(show({__proto__:{multiline:true}}),"");function show(arg){return Object.getOwnPropertyDescriptor(RegExp.prototype,"flags").get.call(arg);}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFlagViews.Wrong.alphabetic
#print axioms JsProof.Test262.RegExpFlagViews.Wrong.prototype

end JsProof.Test262.RegExpFlagViews.Wrong
