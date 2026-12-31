import Test262ArgumentOwnAttributes
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentOwnAttributes.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := ArgumentOwnAttributes.lexAll s | none
  let c ← ArgumentOwnAttributes.parse ts
  return ArgumentOwnAttributes.check c

theorem writable_claim : checked r#"function demo(){return arguments;}var val=demo(7,8);var props=Object.getOwnPropertyNames(val).sort();assert.sameValue(props.indexOf("0")>=0,true);var snap=Object.getOwnPropertyDescriptor(val,"callee");assert.sameValue(snap.value,demo);assert.sameValue(snap.writable,false);"# = some false := by kernel_rfl
theorem configurable_claim : checked r#"function sample(){"use strict";return arguments;}var obj=sample(2,3);var keys=Object.getOwnPropertyNames(obj).sort();assert.sameValue(keys.indexOf("callee")>=0,true);var saved=Object.getOwnPropertyDescriptor(obj,"callee");assert.sameValue(typeof saved.get,"function");assert.sameValue(saved.get,saved.set);assert.sameValue(saved.configurable,true);"# = some false := by kernel_rfl
theorem index_value : checked r#"function show(){return arguments;}var result=show(12,6);var names=Object.getOwnPropertyNames(result).sort();assert.sameValue(names.indexOf("caller") >= 0,false);var info=Object.getOwnPropertyDescriptor(result,"caller");assert.sameValue(info,undefined);var copy=Object.getOwnPropertyDescriptor(result,"1");assert.sameValue(copy.value,12);"# = some false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentOwnAttributes.Wrong.writable_claim
#print axioms JsProof.Test262.ArgumentOwnAttributes.Wrong.configurable_claim
#print axioms JsProof.Test262.ArgumentOwnAttributes.Wrong.index_value

end JsProof.Test262.ArgumentOwnAttributes.Wrong
