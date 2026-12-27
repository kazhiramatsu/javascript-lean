import Test262DataViewAccess
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DataViewAccess.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem receiver_constructor : accepted "assert.throws(TypeError, function() { DataView.buffer; });" = false := by kernel_rfl

theorem receiver_method : accepted "assert.throws(TypeError, function() { DataView.prototype.getInt16; });" = false := by kernel_rfl

theorem setter_read : accepted "var peek = Object.getOwnPropertyDescriptor(DataView.prototype,\"byteLength\").set; var backing = new SharedArrayBuffer(16); assert.throws(TypeError, function() { peek.call(backing); });" = false := by kernel_rfl

theorem invalid_key : accepted "var peek = Object.getOwnPropertyDescriptor(DataView.prototype,\"getInt8\").get; var backing = new SharedArrayBuffer(16); assert.throws(TypeError, function() { peek.call(backing); });" = false := by kernel_rfl

theorem fn_alias : accepted "var peek = Object.getOwnPropertyDescriptor(DataView.prototype,\"byteLength\").get; var backing = new SharedArrayBuffer(16); assert.throws(TypeError, function() { alias.call(backing); });" = false := by kernel_rfl

theorem shadow_global : accepted "var SharedArrayBuffer = Object.getOwnPropertyDescriptor(DataView.prototype,\"byteLength\").get; var backing = new SharedArrayBuffer(16); assert.throws(TypeError, function() { peek.call(backing); });" = false := by kernel_rfl

theorem reused_fn : accepted "var peek = Object.getOwnPropertyDescriptor(DataView.prototype,\"byteLength\").get; var peek = new SharedArrayBuffer(16); assert.throws(TypeError, function() { peek.call(backing); });" = false := by kernel_rfl

theorem fake_arrow : accepted "var peek = Object.getOwnPropertyDescriptor(DataView.prototype,\"byteLength\").get; var backing = new SharedArrayBuffer(16); assert.throws(TypeError, ()?peek.call(backing));" = false := by kernel_rfl

theorem growable : accepted "var peek = Object.getOwnPropertyDescriptor(DataView.prototype,\"byteLength\").get; var backing = new SharedArrayBuffer(16,{maxByteLength:32}); assert.throws(TypeError, function() { peek.call(backing); });" = false := by kernel_rfl

theorem extra_arg : accepted "var peek = Object.getOwnPropertyDescriptor(DataView.prototype,\"byteLength\").get; var backing = new SharedArrayBuffer(16); assert.throws(TypeError, function() { peek.call(backing,0); });" = false := by kernel_rfl

theorem helper_shadow : accepted "var verifyProperty=Object.getOwnPropertyDescriptor(DataView.prototype,\"byteOffset\"); verifyProperty(record.get,\"length\",{enumerable:false, configurable:true, writable:false, value:0,});" = false := by kernel_rfl

theorem repeated_attribute : accepted "var record=Object.getOwnPropertyDescriptor(DataView.prototype,\"byteOffset\"); verifyProperty(record.get,\"length\",{enumerable:false, configurable:true, writable:false, value:0,value:1,});" = false := by kernel_rfl

theorem missing_separator : accepted "var record=Object.getOwnPropertyDescriptor(DataView.prototype,\"byteOffset\"); verifyProperty(record.get,\"length\",{enumerable:false configurable:true, writable:false, value:0,});" = false := by kernel_rfl

theorem different_key : accepted "var record=Object.getOwnPropertyDescriptor(DataView.prototype,\"byteOffset\"); assert.sameValue(record.set, undefined); assert.sameValue(typeof record.get, \"function\"); verifyNotEnumerable(DataView.prototype,\"byteOffset\"); verifyConfigurable(DataView.prototype,\"buffer\");" = false := by kernel_rfl

theorem missing_assertion : accepted "assert.notSameValue(DataView.prototype[Symbol.toStringTag],\"DataView\"); verifyProperty(DataView.prototype, Symbol.toStringTag, {enumerable:false, configurable:true, writable:false});" = false := by kernel_rfl

theorem different_symbol : accepted "assert.sameValue(DataView.prototype[Symbol.iterator],\"DataView\"); verifyProperty(DataView.prototype, Symbol.toStringTag, {enumerable:false, configurable:true, writable:false});" = false := by kernel_rfl

theorem effectful_literal : accepted "var record=Object.getOwnPropertyDescriptor(DataView.prototype,\"byteOffset\"); verifyProperty(record.get,\"length\",{enumerable:false, configurable:true, writable:false, value:record.get(),});" = false := by kernel_rfl

theorem suffix : accepted "verifyPrimordialProperty(DataView.prototype.setUint16,\"length\",{value:2,enumerable:false, configurable:true, writable:false}); throw 1;" = false := by kernel_rfl

end JsProof.Test262.DataViewAccess.Boundary

#print axioms JsProof.Test262.DataViewAccess.Boundary.receiver_constructor
#print axioms JsProof.Test262.DataViewAccess.Boundary.receiver_method
#print axioms JsProof.Test262.DataViewAccess.Boundary.setter_read
#print axioms JsProof.Test262.DataViewAccess.Boundary.invalid_key
#print axioms JsProof.Test262.DataViewAccess.Boundary.fn_alias
#print axioms JsProof.Test262.DataViewAccess.Boundary.shadow_global
#print axioms JsProof.Test262.DataViewAccess.Boundary.reused_fn
#print axioms JsProof.Test262.DataViewAccess.Boundary.fake_arrow
#print axioms JsProof.Test262.DataViewAccess.Boundary.growable
#print axioms JsProof.Test262.DataViewAccess.Boundary.extra_arg
#print axioms JsProof.Test262.DataViewAccess.Boundary.helper_shadow
#print axioms JsProof.Test262.DataViewAccess.Boundary.repeated_attribute
#print axioms JsProof.Test262.DataViewAccess.Boundary.missing_separator
#print axioms JsProof.Test262.DataViewAccess.Boundary.different_key
#print axioms JsProof.Test262.DataViewAccess.Boundary.missing_assertion
#print axioms JsProof.Test262.DataViewAccess.Boundary.different_symbol
#print axioms JsProof.Test262.DataViewAccess.Boundary.effectful_literal
#print axioms JsProof.Test262.DataViewAccess.Boundary.suffix
