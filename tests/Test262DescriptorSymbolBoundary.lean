import Test262DescriptorSymbol
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DescriptorSymbol.Boundary

private def admitted (s : String) : Bool := Id.run do
  let .ok ts := DescriptorSymbol.lexAll s | return false
  return (DescriptorSymbol.parse ts).isSome

theorem excluded_not_in : admitted r#"var k=Symbol('m');var o={};Object.defineProperty(o,k,{value:4,writable:true});assert.sameValue(k instanceof o,true);verifyProperty(o,k,{writable:true,configurable:false});assert.sameValue(Object.prototype.propertyIsEnumerable.call(o,k),false);o[k]=9;assert.sameValue(o[k],9);"# = false := by kernel_rfl
theorem excluded_missing_rhs : admitted r#"var k=Symbol('m');var o={};Object.defineProperty(o,k,{value:4,writable:true});assert.sameValue(k in ,true);verifyProperty(o,k,{writable:true,configurable:false});assert.sameValue(Object.prototype.propertyIsEnumerable.call(o,k),false);o[k]=9;assert.sameValue(o[k],9);"# = false := by kernel_rfl
theorem excluded_wrong_proto : admitted r#"var k=Symbol('m');var o={};Object.defineProperty(o,k,{value:4,writable:true});assert.sameValue(k in o,true);verifyProperty(o,k,{writable:true,configurable:false});assert.sameValue(Object.propertyIsEnumerable.call(o,k),false);o[k]=9;assert.sameValue(o[k],9);"# = false := by kernel_rfl
theorem excluded_bad_flag : admitted r#"var k=Symbol('m');var o={};Object.defineProperty(o,k,{value:4,writable:true});assert.sameValue(k in o,1);verifyProperty(o,k,{writable:true,configurable:false});assert.sameValue(Object.prototype.propertyIsEnumerable.call(o,k),false);o[k]=9;assert.sameValue(o[k],9);"# = false := by kernel_rfl
theorem excluded_comma : admitted r#"var id=Symbol();var another=Symbol();var bag={};Object.defineProperty(bag,id,{value:8,configurable:true});assert.sameValue(another in bag,false);assert.sameValue(id in bag,true);verifyProperty(bag,id,{configurable:true});assert.sameValue(id in bag,false);assert.sameValue(delete bag[id] true);"# = false := by kernel_rfl

#print axioms JsProof.Test262.DescriptorSymbol.Boundary.excluded_not_in
#print axioms JsProof.Test262.DescriptorSymbol.Boundary.excluded_missing_rhs
#print axioms JsProof.Test262.DescriptorSymbol.Boundary.excluded_wrong_proto
#print axioms JsProof.Test262.DescriptorSymbol.Boundary.excluded_bad_flag
#print axioms JsProof.Test262.DescriptorSymbol.Boundary.excluded_comma

end JsProof.Test262.DescriptorSymbol.Boundary
