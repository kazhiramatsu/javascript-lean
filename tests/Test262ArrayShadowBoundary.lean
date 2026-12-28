import Test262ArrayShadow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ArrayShadow.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := ArrayShadow.lexAll s | return false
  return (ArrayShadow.parse ts).isSome

theorem excluded_frame_leak : admitted r#"var list=[];Object.preventExtensions(list);assert.throws(TypeError,function(){var attrs={value:"z"}; Object.defineProperty(list,2,attrs);});Object.defineProperty(list,1,attrs);"# = false := by kernel_rfl
theorem excluded_callback_shadow : admitted r#"var list=[];Object.preventExtensions(list);assert.throws(TypeError,function(){var list={value:"z"}; Object.defineProperty(list,2,attrs);});"# = false := by kernel_rfl
theorem excluded_returned_newline : admitted r#"Object.defineProperty(Array.prototype,"2",{get:function(){return/**/13;},configurable:true});var row=[6,,4];assert.sameValue(row[2],4);"# = false := by kernel_rfl
theorem excluded_swapped : admitted r#"var row=[8,9,10,11];Array.prototype[3]=30;Object.defineProperty(row,1,{configurable:false});assert.throws(TypeError,function(){Object.defineProperties(row,{length:{value:0,writable:false}});Array.prototype[3]=40;});assert.sameValue(fake[0],0);"# = false := by kernel_rfl
theorem excluded_unknown_target : admitted r#"var row=[];Object.defineProperties(row,{length:unknown});"# = false := by kernel_rfl
theorem excluded_named_property : admitted r#"var row=[];Object.defineProperty(row,"keys",{value:7});"# = false := by kernel_rfl
theorem excluded_wrong_owner : admitted r#"var row=[1,2];row[0]=3;assert.sameValue(row[0],3);"# = false := by kernel_rfl
theorem excluded_explicit_ctor : admitted r#"var row=[];Object.defineProperty(Array,"length",{value:3});"# = false := by kernel_rfl
theorem excluded_duplicate : admitted r#"var row=[];Object.defineProperties(row,{"1":{},1:{}});"# = false := by kernel_rfl
theorem excluded_magic_field : admitted r#"var row=[];Object.defineProperty(row,"1",{__proto__:null});"# = false := by kernel_rfl
theorem excluded_truncated : admitted r#"var row=[];assert.throws(TypeError,function(){Object.defineProperties(row,{1:{value:5},2:{get:1}});});assert(row[0]);"# = false := by kernel_rfl
theorem excluded_extra_effect : admitted r#"var row=[8,9,10,11];Array.prototype[3]=30;Object.defineProperty(row,1,{configurable:false});assert.throws(TypeError,function(){Object.defineProperties(row,{length:{value:0,writable:false}});Array.prototype[3]=40;});row.pop();"# = false := by kernel_rfl

#print axioms JsProof.Test262.ArrayShadow.Boundary.excluded_frame_leak
#print axioms JsProof.Test262.ArrayShadow.Boundary.excluded_callback_shadow
#print axioms JsProof.Test262.ArrayShadow.Boundary.excluded_returned_newline
#print axioms JsProof.Test262.ArrayShadow.Boundary.excluded_swapped
#print axioms JsProof.Test262.ArrayShadow.Boundary.excluded_unknown_target
#print axioms JsProof.Test262.ArrayShadow.Boundary.excluded_named_property
#print axioms JsProof.Test262.ArrayShadow.Boundary.excluded_wrong_owner
#print axioms JsProof.Test262.ArrayShadow.Boundary.excluded_explicit_ctor
#print axioms JsProof.Test262.ArrayShadow.Boundary.excluded_duplicate
#print axioms JsProof.Test262.ArrayShadow.Boundary.excluded_magic_field
#print axioms JsProof.Test262.ArrayShadow.Boundary.excluded_truncated
#print axioms JsProof.Test262.ArrayShadow.Boundary.excluded_extra_effect

end JsProof.Test262.ArrayShadow.Boundary
