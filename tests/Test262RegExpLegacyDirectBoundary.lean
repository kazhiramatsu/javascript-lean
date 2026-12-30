import Test262RegExpLegacyDirect
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLegacyDirect.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := RegExpLegacyDirect.lexAll s | return false
  return (RegExpLegacyDirect.parse ts).isSome

theorem excluded_object : admitted r#"["$+","$1"].forEach(function(property){const desc=Object.getOwnPropertyDescriptor(RegExp,property);assert.sameValue(typeof desc.get,"function",property+"?");assert.throws(TypeError,function(){desc.get();},"x"+property+"?");assert.throws(TypeError,function(){desc.get.call(/ /);},"x"+property+"?");assert.throws(TypeError,function(){desc.get.call(RegExp.prototype);},"x"+property+"?");[undefined,null,{},true,false,0,1,"string"].forEach(function(value){assert.throws(TypeError,function(){desc.get.call(RegExp);},"x"+property+"?"+value+"!");});});"# = false := by kernel_rfl
theorem excluded_call_member : admitted r#"["$_","input"].forEach(function(property){const desc=Object.getOwnPropertyDescriptor(RegExp,property);["get","set"].forEach(function(accessor){const messagePrefix=">"+property+":"+accessor+"?";assert.sameValue(typeof desc[accessor],"function",messagePrefix);assert.throws(TypeError,function(){desc[accessor](0);},messagePrefix+"?");assert.throws(TypeError,function(){desc[accessor].call(/ /);},messagePrefix+"?");assert.throws(TypeError,function(){desc[accessor].call(RegExp.prototype);},messagePrefix+"?");[undefined,null,{},true,false,0,1,"string"].forEach(function(value){assert.throws(TypeError,function(){desc[accessor].call(value);},messagePrefix+"?"+value+"!");});});});"# = false := by kernel_rfl
theorem excluded_loop_end : admitted r#"for(let i=1;i<=7;i++){const property="$"+i;const desc=Object.getOwnPropertyDescriptor(RegExp,property);assert.sameValue(typeof desc.get,"function",property+"?");assert.throws(TypeError,function(){desc.get();},"x"+property+"?");assert.throws(TypeError,function(){desc.get.call(/ /);},"x"+property+"?");assert.throws(TypeError,function(){desc.get.call(RegExp.prototype);},"x"+property+"?");[undefined,null,{},true,false,0,1,"string"].forEach(function(value){assert.throws(TypeError,function(){desc.get.call(value);},"x"+property+"?"+value+"!");});}"# = false := by kernel_rfl
theorem excluded_wrong_call : admitted r#"["$+","$1"].forEach(function(property){const desc=Object.getOwnPropertyDescriptor(RegExp,property);assert.sameValue(typeof desc.get,"function",property+"?");assert.throws(TypeError,function(){desc.get();},"x"+property+"?");assert.throws(TypeError,function(){desc.get.call(/ /g);},"x"+property+"?");assert.throws(TypeError,function(){desc.get.call(RegExp.prototype);},"x"+property+"?");[undefined,null,{},true,false,0,1,"string"].forEach(function(value){assert.throws(TypeError,function(){desc.get.call(value);},"x"+property+"?"+value+"!");});});"# = false := by kernel_rfl
theorem excluded_omitted : admitted r#"["$+","$1"].forEach(function(property){const desc=Object.getOwnPropertyDescriptor(RegExp,property);assert.sameValue(typeof desc.get,"function",property+"?");assert.throws(TypeError,function(){desc.get();},"x"+property+"?");assert.throws(TypeError,function(){desc.get.call(/ /);},"x"+property+"?");assert.throws(TypeError,function(){desc.get.call(RegExp.prototype);},"x"+property+"?");[undefined,null,{},true,0,1,"string"].forEach(function(value){assert.throws(TypeError,function(){desc.get.call(value);},"x"+property+"?"+value+"!");});});"# = false := by kernel_rfl
theorem excluded_late : admitted r#"for(let i=1;i<=9;i++){const property="$"+i;const desc=Object.getOwnPropertyDescriptor(RegExp,property);assert.sameValue(typeof desc.get,"function",property+"?");assert.throws(TypeError,function(){desc.get();},"x"+property+"?");assert.throws(TypeError,function(){desc.get.call(/ /);},"x"+property+"?");assert.throws(TypeError,function(){desc.get.call(RegExp.prototype);},"x"+property+"?");[undefined,null,{},true,false,0,1,"string"].forEach(function(value){assert.throws(TypeError,function(){desc.get.call(value);},"x"+property+"?"+value+"!");});}x();"# = false := by kernel_rfl

#print axioms JsProof.Test262.RegExpLegacyDirect.Boundary.excluded_object
#print axioms JsProof.Test262.RegExpLegacyDirect.Boundary.excluded_call_member
#print axioms JsProof.Test262.RegExpLegacyDirect.Boundary.excluded_loop_end
#print axioms JsProof.Test262.RegExpLegacyDirect.Boundary.excluded_wrong_call
#print axioms JsProof.Test262.RegExpLegacyDirect.Boundary.excluded_omitted
#print axioms JsProof.Test262.RegExpLegacyDirect.Boundary.excluded_late

end JsProof.Test262.RegExpLegacyDirect.Boundary
