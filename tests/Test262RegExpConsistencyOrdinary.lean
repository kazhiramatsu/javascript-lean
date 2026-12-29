import Test262RegExpConsistency
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpConsistency.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpConsistency.lexAll s | none
  let c ← RegExpConsistency.parse ts
  return RegExpConsistency.check c

theorem capture_then_read : checked r#"Reflect.defineProperty(RegExp,"_mark",{writable:false,configurable:false}); var old=Reflect.getOwnPropertyDescriptor(RegExp,"_mark"); if(old && old.configurable===false && old.writable===false){/(m)/.exec("ample"); var now=Reflect.getOwnPropertyDescriptor(RegExp,"_mark"); assert.sameValue(old.value,now.value);}"# = some true := by kernel_rfl
theorem status : checked r#"if(Reflect.defineProperty(RegExp, "_fixed", {writable:false, configurable:false})){var before=Reflect.getOwnPropertyDescriptor(RegExp,"_fixed"); assert.sameValue(before.configurable,false);}"# = some true := by kernel_rfl
theorem locked_status : checked r#"if(Reflect.defineProperty(RegExp, "$1", {writable:false, configurable:false})){var before=Reflect.getOwnPropertyDescriptor(RegExp,"$1"); assert.sameValue(before.configurable,false);}"# = some true := by kernel_rfl

#print axioms JsProof.Test262.RegExpConsistency.Ordinary.capture_then_read
#print axioms JsProof.Test262.RegExpConsistency.Ordinary.status
#print axioms JsProof.Test262.RegExpConsistency.Ordinary.locked_status

end JsProof.Test262.RegExpConsistency.Ordinary
