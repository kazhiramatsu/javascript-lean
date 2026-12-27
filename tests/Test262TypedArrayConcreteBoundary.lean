import Test262TypedArrayConcrete
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.TypedArrayConcrete.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem wrong_ctor : accepted "assert.sameValue(isConstructor(Int8Array),true);new Int16Array();" = false := by kernel_rfl

theorem positive_argument : accepted "assert.sameValue(isConstructor(Int8Array),true);new Int8Array(1);" = false := by kernel_rfl

theorem effect_argument : accepted "assert.sameValue(isConstructor(Uint32Array),true);new Uint32Array(effect());" = false := by kernel_rfl

theorem other_target : accepted "assert.sameValue(isConstructor(Array),true);new Array();" = false := by kernel_rfl

theorem missing_new : accepted "assert.sameValue(isConstructor(Uint32Array),true);" = false := by kernel_rfl

theorem late_effect : accepted "assert.sameValue(Uint16Array.BYTES_PER_ELEMENT,2);verifyNotEnumerable(Uint16Array,'BYTES_PER_ELEMENT');verifyNotWritable(Uint16Array,'BYTES_PER_ELEMENT');verifyNotConfigurable(Uint16Array,'BYTES_PER_ELEMENT');throw 0;" = false := by kernel_rfl

theorem extra_writable_key : accepted "assert.sameValue(Uint16Array.BYTES_PER_ELEMENT,2);verifyNotEnumerable(Uint16Array,'BYTES_PER_ELEMENT');verifyNotWritable(Uint16Array,'BYTES_PER_ELEMENT','name');verifyNotConfigurable(Uint16Array,'BYTES_PER_ELEMENT');" = false := by kernel_rfl

theorem changed_after_read : accepted "assert.sameValue(Uint16Array.BYTES_PER_ELEMENT,2);verifyNotEnumerable(Int8Array,'BYTES_PER_ELEMENT');verifyNotWritable(Uint16Array,'BYTES_PER_ELEMENT');verifyNotConfigurable(Uint16Array,'BYTES_PER_ELEMENT');" = false := by kernel_rfl

theorem mixed_sites : accepted "assert.sameValue(Uint16Array.BYTES_PER_ELEMENT,2);verifyNotEnumerable(Uint16Array,'BYTES_PER_ELEMENT');verifyNotWritable(Uint16Array.prototype,'BYTES_PER_ELEMENT');verifyNotConfigurable(Uint16Array,'BYTES_PER_ELEMENT');" = false := by kernel_rfl

theorem incomplete : accepted "assert.sameValue(Uint16Array.BYTES_PER_ELEMENT,2);verifyNotEnumerable(Uint16Array,'BYTES_PER_ELEMENT');verifyNotWritable(Uint16Array,'BYTES_PER_ELEMENT');" = false := by kernel_rfl

theorem repeated_attribute : accepted "verifyProperty(Int8Array,'length',{writable:false,enumerable:false,configurable:true,writable:false,value:3});" = false := by kernel_rfl

theorem restore : accepted "verifyProperty(Int8Array,'length',{enumerable:false,configurable:true,writable:false,value:3},{restore:true});" = false := by kernel_rfl

theorem unknown : accepted "verifyProperty(Int8Array,'prototype',{enumerable:false,configurable:false,writable:false,value:e});" = false := by kernel_rfl

theorem injected : accepted "assert.sameValue(typeof Uint8Array,'function');0;" = false := by kernel_rfl

theorem effect_body : accepted "assert.throws(TypeError,function(){side();Uint16Array.prototype.buffer;});" = false := by kernel_rfl

theorem unknown_property : accepted "assert.throws(TypeError,function(){Uint16Array.prototype.other;});" = false := by kernel_rfl

theorem tag_string : accepted "assert.throws(TypeError,function(){Uint16Array.prototype['[Symbol.toStringTag]'];});" = false := by kernel_rfl

theorem arbitrary_helper : accepted "assert.sameValue(Uint16Array.BYTES_PER_ELEMENT,2);check(Uint16Array,'BYTES_PER_ELEMENT');verifyNotWritable(Uint16Array,'BYTES_PER_ELEMENT');verifyNotConfigurable(Uint16Array,'BYTES_PER_ELEMENT');" = false := by kernel_rfl

theorem declaration : accepted "let Int8Array = Uint8Array;assert.sameValue(isConstructor(Int8Array),true);new Int8Array();" = false := by kernel_rfl

end JsProof.Test262.TypedArrayConcrete.Boundary

#print axioms JsProof.Test262.TypedArrayConcrete.Boundary.wrong_ctor
#print axioms JsProof.Test262.TypedArrayConcrete.Boundary.positive_argument
#print axioms JsProof.Test262.TypedArrayConcrete.Boundary.effect_argument
#print axioms JsProof.Test262.TypedArrayConcrete.Boundary.other_target
#print axioms JsProof.Test262.TypedArrayConcrete.Boundary.missing_new
#print axioms JsProof.Test262.TypedArrayConcrete.Boundary.late_effect
#print axioms JsProof.Test262.TypedArrayConcrete.Boundary.extra_writable_key
#print axioms JsProof.Test262.TypedArrayConcrete.Boundary.changed_after_read
#print axioms JsProof.Test262.TypedArrayConcrete.Boundary.mixed_sites
#print axioms JsProof.Test262.TypedArrayConcrete.Boundary.incomplete
#print axioms JsProof.Test262.TypedArrayConcrete.Boundary.repeated_attribute
#print axioms JsProof.Test262.TypedArrayConcrete.Boundary.restore
#print axioms JsProof.Test262.TypedArrayConcrete.Boundary.unknown
#print axioms JsProof.Test262.TypedArrayConcrete.Boundary.injected
#print axioms JsProof.Test262.TypedArrayConcrete.Boundary.effect_body
#print axioms JsProof.Test262.TypedArrayConcrete.Boundary.unknown_property
#print axioms JsProof.Test262.TypedArrayConcrete.Boundary.tag_string
#print axioms JsProof.Test262.TypedArrayConcrete.Boundary.arbitrary_helper
#print axioms JsProof.Test262.TypedArrayConcrete.Boundary.declaration
