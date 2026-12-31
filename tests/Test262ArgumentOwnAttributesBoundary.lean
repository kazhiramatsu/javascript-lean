import Test262ArgumentOwnAttributes
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArgumentOwnAttributes.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ArgumentOwnAttributes.lexAll s | return false
  return (ArgumentOwnAttributes.parse ts).isSome

theorem excluded_inner_break : admitted r#"function demo(){return
arguments;}var val=demo(7,8);var props=Object.getOwnPropertyNames(val).sort();assert.sameValue(props.indexOf("0")>=0,true);var snap=Object.getOwnPropertyDescriptor(val,"callee");assert.sameValue(snap.value,demo);assert.sameValue(snap.writable,true);"# = false := by kernel_rfl
theorem excluded_quoted : admitted r#"function sample(){"use\x20strict";return arguments;}var obj=sample(2,3);var keys=Object.getOwnPropertyNames(obj).sort();assert.sameValue(keys.indexOf("callee")>=0,true);var saved=Object.getOwnPropertyDescriptor(obj,"callee");assert.sameValue(typeof saved.get,"function");assert.sameValue(saved.get,saved.set);assert.sameValue(saved.configurable,false);"# = false := by kernel_rfl
theorem excluded_reused : admitted r#"function sample(){"use strict";return arguments;}var obj=sample(2,3);var keys=Object.getOwnPropertyNames(obj).sort();assert.sameValue(keys.indexOf("callee")>=0,true);var saved=Object.getOwnPropertyDescriptor(obj,"callee");assert.sameValue(typeof saved.get,"function");assert.sameValue(saved.get,saved.set);assert.sameValue(saved.configurable,false);function demo(){return arguments;}var val=demo(7,8);var props=Object.getOwnPropertyNames(val).sort();assert.sameValue(props.indexOf("0")>=0,true);var keys=Object.getOwnPropertyDescriptor(val,"callee");assert.sameValue(keys.value,demo);assert.sameValue(keys.writable,true);"# = false := by kernel_rfl
theorem excluded_cross : admitted r#"function demo(){return arguments;}var val=demo(7,8);var props=Object.getOwnPropertyNames(val).sort();assert.sameValue(props.indexOf("0")>=0,true);var snap=Object.getOwnPropertyDescriptor(val,"callee");assert.sameValue(snap.value,demo);assert.sameValue(snap.writable,true);function sample(){"use strict";return arguments;}var obj=sample(2,3);var keys=Object.getOwnPropertyNames(obj).sort();assert.sameValue(keys.indexOf("callee")>=0,true);var saved=Object.getOwnPropertyDescriptor(obj,"callee");assert.sameValue(typeof saved.get,"function");assert.sameValue(saved.get,snap.set);assert.sameValue(saved.configurable,false);"# = false := by kernel_rfl
theorem excluded_ambiguous : admitted r#"function sample(){"use strict";return arguments;}var obj=sample(2,3);var keys=Object.getOwnPropertyNames(obj).sort();assert.sameValue(keys.indexOf("callee")>=0,true);var saved=Object.getOwnPropertyDescriptor(obj,"callee");assert.sameValue(typeof saved.get,"function");assert.sameValue(saved.get,sample);assert.sameValue(saved.configurable,false);"# = false := by kernel_rfl
theorem excluded_gap : admitted r#"function demo(){return arguments;}var val=demo(7,8);var props=Object.getOwnPropertyNames(val).sort();assert.sameValue(props.indexOf("0")> =0,true);var snap=Object.getOwnPropertyDescriptor(val,"callee");assert.sameValue(snap.value,demo);assert.sameValue(snap.writable,true);"# = false := by kernel_rfl
theorem excluded_replaced : admitted r#"function demo(){return arguments;}var val=missing(7,8);var props=Object.getOwnPropertyNames(val).sort();assert.sameValue(props.indexOf("0")>=0,true);var snap=Object.getOwnPropertyDescriptor(val,"callee");assert.sameValue(snap.value,demo);assert.sameValue(snap.writable,true);"# = false := by kernel_rfl
theorem excluded_side_effect : admitted r#"function demo(){return arguments;}var val=demo(7,8);var props=Object.getOwnPropertyNames(val).sort();assert.sameValue(props.indexOf("0")>=0,true);var snap=Object.getOwnPropertyDescriptor(val,"callee");assert.sameValue(snap.value,demo);assert.sameValue(snap.writable,true);snap.value();"# = false := by kernel_rfl
theorem excluded_misspelled : admitted r#"function show(){return arguments;}var result=show(12,6);var names=Object.getOwnPropertyNames(result).sort();assert.sameValue(names.indexOf("caller") >= 0,false);var info=Object.getOwnPropertyDescriptor(result,"caller");assert.sameValue(info,undefined);var copy=Object.getOwnPropertyDescriptor(result,"1");assert.sameValue(copy.hasOwnProperty,6);"# = false := by kernel_rfl
theorem excluded_shadow : admitted r#"function demo(){return arguments;}var Object=demo(7,8);var props=Object.getOwnPropertyNames(val).sort();assert.sameValue(props.indexOf("0")>=0,true);var snap=Object.getOwnPropertyDescriptor(val,"callee");assert.sameValue(snap.value,demo);assert.sameValue(snap.writable,true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.ArgumentOwnAttributes.Boundary.excluded_inner_break
#print axioms JsProof.Test262.ArgumentOwnAttributes.Boundary.excluded_quoted
#print axioms JsProof.Test262.ArgumentOwnAttributes.Boundary.excluded_reused
#print axioms JsProof.Test262.ArgumentOwnAttributes.Boundary.excluded_cross
#print axioms JsProof.Test262.ArgumentOwnAttributes.Boundary.excluded_ambiguous
#print axioms JsProof.Test262.ArgumentOwnAttributes.Boundary.excluded_gap
#print axioms JsProof.Test262.ArgumentOwnAttributes.Boundary.excluded_replaced
#print axioms JsProof.Test262.ArgumentOwnAttributes.Boundary.excluded_side_effect
#print axioms JsProof.Test262.ArgumentOwnAttributes.Boundary.excluded_misspelled
#print axioms JsProof.Test262.ArgumentOwnAttributes.Boundary.excluded_shadow

end JsProof.Test262.ArgumentOwnAttributes.Boundary
