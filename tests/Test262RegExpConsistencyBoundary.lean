import Test262RegExpConsistency
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpConsistency.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpConsistency.lexAll s | return false
  return (RegExpConsistency.parse ts).isSome

theorem excluded_other_property : admitted r#"Reflect.defineProperty(RegExp,"_next",{writable:false,configurable:false}); var old=Reflect.getOwnPropertyDescriptor(RegExp,"_mark"); if(old && old.configurable===false && old.writable===false){/(m)/.exec("ample"); var now=Reflect.getOwnPropertyDescriptor(RegExp,"_mark"); assert.sameValue(old.value,now.value);}"# = false := by kernel_rfl
theorem excluded_wrong_condition : admitted r#"Reflect.defineProperty(RegExp,"_mark",{writable:false,configurable:false}); var old=Reflect.getOwnPropertyDescriptor(RegExp,"_mark"); if(old && old.configurable===true && old.writable===false){/(m)/.exec("ample"); var now=Reflect.getOwnPropertyDescriptor(RegExp,"_mark"); assert.sameValue(old.value,now.value);}"# = false := by kernel_rfl
theorem excluded_bad_exec : admitted r#"Reflect.defineProperty(RegExp,"_mark",{writable:false,configurable:false}); var old=Reflect.getOwnPropertyDescriptor(RegExp,"_mark"); if(old && old.configurable===false && old.writable===false){/(m)/.test("ample"); var now=Reflect.getOwnPropertyDescriptor(RegExp,"_mark"); assert.sameValue(old.value,now.value);}"# = false := by kernel_rfl
theorem excluded_multi_group : admitted r#"Reflect.defineProperty(RegExp,"_mark",{writable:false,configurable:false}); var old=Reflect.getOwnPropertyDescriptor(RegExp,"_mark"); if(old && old.configurable===false && old.writable===false){/(m)(p)/.exec("ample"); var now=Reflect.getOwnPropertyDescriptor(RegExp,"_mark"); assert.sameValue(old.value,now.value);}"# = false := by kernel_rfl
theorem excluded_aliased : admitted r#"Reflect.defineProperty(RegExp,"_mark",{writable:false,configurable:false}); var old=Reflect.getOwnPropertyDescriptor(RegExp,"_mark"); if(old && old.configurable===false && old.writable===false){/(m)/.exec("ample"); var old=Reflect.getOwnPropertyDescriptor(RegExp,"_mark"); assert.sameValue(old.value,now.value);}"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"if(Reflect.defineProperty(RegExp, "_fixed", {writable:false, configurable:false})){var Reflect=Reflect.getOwnPropertyDescriptor(RegExp,"_fixed"); assert.sameValue(Reflect.configurable,false);}"# = false := by kernel_rfl
theorem excluded_label : admitted r#"if(Reflect.defineProperty(RegExp, "_fixed", {writable:false, configurable:false})){var before=Reflect.getOwnPropertyDescriptor(RegExp,"_fixed"); assert.sameValue(before.configurable,false, sideEffect());}"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpConsistency.Boundary.excluded_other_property
#print axioms JsProof.Test262.RegExpConsistency.Boundary.excluded_wrong_condition
#print axioms JsProof.Test262.RegExpConsistency.Boundary.excluded_bad_exec
#print axioms JsProof.Test262.RegExpConsistency.Boundary.excluded_multi_group
#print axioms JsProof.Test262.RegExpConsistency.Boundary.excluded_aliased
#print axioms JsProof.Test262.RegExpConsistency.Boundary.excluded_shadow
#print axioms JsProof.Test262.RegExpConsistency.Boundary.excluded_label

end JsProof.Test262.RegExpConsistency.Boundary
