import Test262ArgumentOwnAttributes
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentOwnAttributes.Ordinary

private def checked (s : String) : Option Bool := do
  let .ok ts := ArgumentOwnAttributes.lexAll s | none
  let c ← ArgumentOwnAttributes.parse ts
  return ArgumentOwnAttributes.check c

theorem original_callee : checked r#"function demo(){return arguments;}var val=demo(7,8);var props=Object.getOwnPropertyNames(val).sort();assert.sameValue(props.indexOf("0")>=0,true);var snap=Object.getOwnPropertyDescriptor(val,"callee");assert.sameValue(snap.value,demo);assert.sameValue(snap.writable,true);"# = some true := by kernel_rfl
theorem same_thrower : checked r#"function sample(){"use strict";return arguments;}var obj=sample(2,3);var keys=Object.getOwnPropertyNames(obj).sort();assert.sameValue(keys.indexOf("callee")>=0,true);var saved=Object.getOwnPropertyDescriptor(obj,"callee");assert.sameValue(typeof saved.get,"function");assert.sameValue(saved.get,saved.set);assert.sameValue(saved.configurable,false);"# = some true := by kernel_rfl
theorem absent_caller : checked r#"function show(){return arguments;}var result=show(12,6);var names=Object.getOwnPropertyNames(result).sort();assert.sameValue(names.indexOf("caller") >= 0,false);var info=Object.getOwnPropertyDescriptor(result,"caller");assert.sameValue(info,undefined);var copy=Object.getOwnPropertyDescriptor(result,"1");assert.sameValue(copy.value,6);"# = some true := by kernel_rfl

#print axioms JsProof.Test262.ArgumentOwnAttributes.Ordinary.original_callee
#print axioms JsProof.Test262.ArgumentOwnAttributes.Ordinary.same_thrower
#print axioms JsProof.Test262.ArgumentOwnAttributes.Ordinary.absent_caller

end JsProof.Test262.ArgumentOwnAttributes.Ordinary
