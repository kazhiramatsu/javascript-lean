import Test262RegExpFlagViews
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpFlagViews.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpFlagViews.lexAll s | return false
  return (RegExpFlagViews.parse ts).isSome

theorem excluded_key : admitted r#"assert.sameValue(show({}),"");function show(arg){return Object.getOwnPropertyDescriptor(RegExp.prototype,"source").get.call(arg);}"# = false := by kernel_rfl
theorem excluded_repeated : admitted r#"assert.sameValue(show({sticky:true,sticky:false}),"");function show(arg){return Object.getOwnPropertyDescriptor(RegExp.prototype,"flags").get.call(arg);}"# = false := by kernel_rfl
theorem excluded_wrong_trap : admitted r#"assert.sameValue(show(new Proxy({},{has(){return true;}})),"dgimsuvy");function show(arg){return Object.getOwnPropertyDescriptor(RegExp.prototype,"flags").get.call(arg);}"# = false := by kernel_rfl
theorem excluded_restricted : admitted r#"assert.sameValue(show(new Proxy({},{get(){return
true;}})),"dgimsuvy");function show(arg){return Object.getOwnPropertyDescriptor(RegExp.prototype,"flags").get.call(arg);}"# = false := by kernel_rfl
theorem excluded_duplicate_flag : admitted r#"assert.sameValue(/a/gg.flags,"g");function show(arg){return Object.getOwnPropertyDescriptor(RegExp.prototype,"flags").get.call(arg);}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"assert.sameValue(show({}),"");function show(Object){return Object.getOwnPropertyDescriptor(RegExp.prototype,"flags").get.call(arg);}"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpFlagViews.Boundary.excluded_key
#print axioms JsProof.Test262.RegExpFlagViews.Boundary.excluded_repeated
#print axioms JsProof.Test262.RegExpFlagViews.Boundary.excluded_wrong_trap
#print axioms JsProof.Test262.RegExpFlagViews.Boundary.excluded_restricted
#print axioms JsProof.Test262.RegExpFlagViews.Boundary.excluded_duplicate_flag
#print axioms JsProof.Test262.RegExpFlagViews.Boundary.excluded_shadow

end JsProof.Test262.RegExpFlagViews.Boundary
