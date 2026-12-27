import Test262TypedArrayBrand
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedArrayBrands.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem shadow_TypedArray : accepted "var TypedArray={};assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem shadow_Int8Array : accepted "var Int8Array={};assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem shadow_DataView : accepted "var DataView={};assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem shadow_ArrayBuffer : accepted "var ArrayBuffer={};assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem shadow_Symbol : accepted "var Symbol={};assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem shadow_Object : accepted "var Object={};assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem shadow_assert : accepted "var assert={};assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem shadow_TypeError : accepted "var TypeError={};assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem shadow_arguments : accepted "var arguments={};assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem shadow_eval : accepted "var eval={};assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem shadow_undefined : accepted "var undefined={};assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem shadow_testWithAllTypedArrayConstructors : accepted "var testWithAllTypedArrayConstructors={};assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem shadow_makeArray : accepted "var makeArray={};assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem shadow_typedArrayConstructors : accepted "var typedArrayConstructors={};assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem shadow_makeIterable : accepted "var makeIterable={};assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem shadow_copyIntoArrayBuffer : accepted "var copyIntoArrayBuffer={};assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem shadow_makeImmutableArrayBuffer : accepted "var makeImmutableArrayBuffer={};assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem shadow_constructor : accepted "var constructor={};assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem shadow___proto__ : accepted "var __proto__={};assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem shadow_toString : accepted "var toString={};assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem empty : accepted "var x=TypedArray;" = false := by kernel_rfl

theorem alien : accepted "assert.sameValue(typeof Int8Array,'function');" = false := by kernel_rfl

theorem hidden : accepted "// TypedArray\nassert.sameValue(typeof Int8Array,'function');" = false := by kernel_rfl

theorem trailing : accepted "assert.sameValue(typeof TypedArray,'function');void 0;" = false := by kernel_rfl

theorem trailing_effect : accepted "assert.sameValue(typeof TypedArray,'function');TypedArray.prototype.map=0;" = false := by kernel_rfl

theorem wrong_helper : accepted "assert.throws(RangeError,function(){TypedArray();});" = false := by kernel_rfl

theorem throw_after : accepted "assert.throws(TypeError,function(){TypedArray();throw 1;});" = false := by kernel_rfl

theorem no_call : accepted "assert.throws(TypeError,TypedArray);" = false := by kernel_rfl

theorem line_break : accepted "assert.throws(TypeError,function(){return\nTypedArray();});" = false := by kernel_rfl

theorem arrow : accepted "assert.throws(TypeError,()=>TypedArray());" = false := by kernel_rfl

theorem comma_call : accepted "assert.throws(TypeError,function(){(0,TypedArray)();});" = false := by kernel_rfl

theorem suffix_comment : accepted "assert.sameValue(typeof TypedArray,'function');/*" = false := by kernel_rfl

theorem concatenated : accepted "assert.sameValue(typeof TypedArray,'fun'+'ction');" = false := by kernel_rfl

theorem replacement : accepted "TypedArray={};assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem wrong_descriptor : accepted "var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,'length').set;assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem alien_symbol : accepted "var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol.test).get;assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem data_view : accepted "var v=new DataView(new ArrayBuffer(8),0);assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem allocator : accepted "var v=new Int8Array(4097);assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem invalid_new : accepted "var v=new TypedArray();assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem duplicate_member : accepted "var v=TypedArray.prototype.map.call;assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem async_callback : accepted "assert.throws(TypeError,async function(){TypedArray();});" = false := by kernel_rfl

theorem misnamed_method : accepted "var m={m(){}}.n;assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem not_identifier : accepted "var m=TypedArray.prototype.>=;assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem dangling_comma : accepted "assert.sameValue(typeof TypedArray,'function',);" = false := by kernel_rfl

theorem dynamic_message : accepted "assert.sameValue(typeof TypedArray,'function',TypedArray);" = false := by kernel_rfl

theorem nested_expected : accepted "assert.sameValue(typeof TypedArray,foo());" = false := by kernel_rfl

theorem symbol_named : accepted "var g=Object.getOwnPropertyDescriptor(TypedArray.prototype,Symbol['toStringTag']).get;assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

theorem external : accepted "var x=external();assert.sameValue(typeof TypedArray,'function');" = false := by kernel_rfl

end JsProof.Test262.TypedArrayBrands.Boundary

#print axioms JsProof.Test262.TypedArrayBrands.Boundary.shadow_TypedArray
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.shadow_Int8Array
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.shadow_DataView
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.shadow_ArrayBuffer
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.shadow_Symbol
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.shadow_Object
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.shadow_assert
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.shadow_TypeError
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.shadow_arguments
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.shadow_eval
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.shadow_undefined
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.shadow_testWithAllTypedArrayConstructors
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.shadow_makeArray
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.shadow_typedArrayConstructors
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.shadow_makeIterable
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.shadow_copyIntoArrayBuffer
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.shadow_makeImmutableArrayBuffer
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.shadow_constructor
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.shadow___proto__
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.shadow_toString
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.empty
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.alien
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.hidden
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.trailing
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.trailing_effect
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.wrong_helper
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.throw_after
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.no_call
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.line_break
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.arrow
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.comma_call
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.suffix_comment
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.concatenated
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.replacement
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.wrong_descriptor
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.alien_symbol
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.data_view
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.allocator
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.invalid_new
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.duplicate_member
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.async_callback
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.misnamed_method
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.not_identifier
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.dangling_comma
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.dynamic_message
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.nested_expected
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.symbol_named
#print axioms JsProof.Test262.TypedArrayBrands.Boundary.external
