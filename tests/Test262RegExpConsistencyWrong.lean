import Test262RegExpConsistency
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpConsistency.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpConsistency.lexAll s | none
  let c ← RegExpConsistency.parse ts
  return RegExpConsistency.check c

theorem wrong_value : checked r#"Reflect.defineProperty(RegExp,"_mark",{writable:false,configurable:false}); var old=Reflect.getOwnPropertyDescriptor(RegExp,"_mark"); if(old && old.configurable===false && old.writable===false){/(m)/.exec("ample"); var now=Reflect.getOwnPropertyDescriptor(RegExp,"_mark"); assert.sameValue(old.value,now.writable);}"# = some false := by kernel_rfl
theorem wrong_status : checked r#"if(Reflect.defineProperty(RegExp, "_fixed", {writable:false, configurable:false})){var before=Reflect.getOwnPropertyDescriptor(RegExp,"_fixed"); assert.sameValue(before.configurable,true);}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpConsistency.Wrong.wrong_value
#print axioms JsProof.Test262.RegExpConsistency.Wrong.wrong_status

end JsProof.Test262.RegExpConsistency.Wrong
