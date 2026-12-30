import Test262RegExpLegacyDirect
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.RegExpLegacyDirect.Wrong

private def checked (s : String) : Option Bool := do
  let .ok ts := RegExpLegacyDirect.lexAll s | none
  let c ← RegExpLegacyDirect.parse ts
  return RegExpLegacyDirect.check c

theorem wrong_receiver_error : checked r#"["$+","$1"].forEach(function(property){const desc=Object.getOwnPropertyDescriptor(RegExp,property);assert.sameValue(typeof desc.get,"function",property+"?");assert.throws(RangeError,function(){desc.get();},"x"+property+"?");assert.throws(TypeError,function(){desc.get.call(/ /);},"x"+property+"?");assert.throws(TypeError,function(){desc.get.call(RegExp.prototype);},"x"+property+"?");[undefined,null,{},true,false,0,1,"string"].forEach(function(value){assert.throws(TypeError,function(){desc.get.call(value);},"x"+property+"?"+value+"!");});});"# = some false := by kernel_rfl
theorem missing_setter : checked r#"["$3","input"].forEach(function(property){const desc=Object.getOwnPropertyDescriptor(RegExp,property);["get","set"].forEach(function(accessor){const messagePrefix=">"+property+":"+accessor+"?";assert.sameValue(typeof desc[accessor],"function",messagePrefix);assert.throws(TypeError,function(){desc[accessor]();},messagePrefix+"?");assert.throws(TypeError,function(){desc[accessor].call(/ /);},messagePrefix+"?");assert.throws(TypeError,function(){desc[accessor].call(RegExp.prototype);},messagePrefix+"?");[undefined,null,{},true,false,0,1,"string"].forEach(function(value){assert.throws(TypeError,function(){desc[accessor].call(value);},messagePrefix+"?"+value+"!");});});});"# = some false := by kernel_rfl
theorem missing_method : checked r#"for(let i=1;i<=9;i++){const property="$"+i;const desc=Object.getOwnPropertyDescriptor(RegExp,property);assert.sameValue(typeof desc.get,"number",property+"?");assert.throws(TypeError,function(){desc.get();},"x"+property+"?");assert.throws(TypeError,function(){desc.get.call(/ /);},"x"+property+"?");assert.throws(TypeError,function(){desc.get.call(RegExp.prototype);},"x"+property+"?");[undefined,null,{},true,false,0,1,"string"].forEach(function(value){assert.throws(TypeError,function(){desc.get.call(value);},"x"+property+"?"+value+"!");});}"# = some false := by kernel_rfl

#print axioms JsProof.Test262.RegExpLegacyDirect.Wrong.wrong_receiver_error
#print axioms JsProof.Test262.RegExpLegacyDirect.Wrong.missing_setter
#print axioms JsProof.Test262.RegExpLegacyDirect.Wrong.missing_method

end JsProof.Test262.RegExpLegacyDirect.Wrong
