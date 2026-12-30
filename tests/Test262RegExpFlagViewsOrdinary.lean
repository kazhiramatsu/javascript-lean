import Test262RegExpFlagViews
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFlagViews.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpFlagViews.lexAll s | none
  let c ← RegExpFlagViews.parse ts
  return RegExpFlagViews.check c

theorem mixed : checked r#"assert.sameValue(RegExp.prototype.flags,"");assert.sameValue(/pq/ygdi.flags,"dgiy");assert.sameValue(RegExp("", "mgu").flags,"gmu");assert.sameValue(show({}),"");assert.sameValue(show({__proto__:{ignoreCase:1, sticky:true}}),"iy");assert.sameValue(show(new Proxy({},{get(){return true;}})),"dgimsuvy");assert.throws(TypeError,()=>show(true));function show(arg){return Object.getOwnPropertyDescriptor(RegExp.prototype,"flags").get.call(arg);}"# = some true := by kernel_rfl
theorem truth : checked r#"assert.sameValue(show({unicodeSets:true,dotAll:0,global:1,multiline:""}),"gv");function show(arg){return Object.getOwnPropertyDescriptor(RegExp.prototype,"flags").get.call(arg);}"# = some true := by kernel_rfl
theorem silent : checked r#"assert.sameValue(show(new Proxy({},{get(){return false;}})),"");assert.throws(TypeError,()=>show());function show(arg){return Object.getOwnPropertyDescriptor(RegExp.prototype,"flags").get.call(arg);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpFlagViews.Ordinary.mixed
#print axioms JsProof.Test262.RegExpFlagViews.Ordinary.truth
#print axioms JsProof.Test262.RegExpFlagViews.Ordinary.silent

end JsProof.Test262.RegExpFlagViews.Ordinary
