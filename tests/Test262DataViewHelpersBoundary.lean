import Test262DataViewHelpers
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DataViewHelpers.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem constructor_target : accepted "assert.sameValue(isConstructor(ArrayBuffer), true); new DataView(new ArrayBuffer(1));" = false := by kernel_rfl

theorem constructor_guard : accepted "assert.sameValue(isConstructor(DataView), true); DataView(new ArrayBuffer(1));" = false := by kernel_rfl

theorem constructor_extra : accepted "assert.sameValue(isConstructor(DataView), true && false); new DataView(new ArrayBuffer(1));" = false := by kernel_rfl

theorem shared_detach : accepted "var seen = 0; var index = { valueOf: function() { seen += 1; return 0; } }; var buf = new SharedArrayBuffer(0); $DETACHBUFFER(buf); assert.throws(TypeError,function(){ new DataView(buf,index); }); assert.sameValue(seen, 1);" = false := by kernel_rfl

theorem bad_add : accepted "var seen = 0; var index = { valueOf: function() { seen + = 1; return 0; } }; var buf = new ArrayBuffer(0); $DETACHBUFFER(buf); assert.throws(TypeError,function(){ new DataView(buf,index); }); assert.sameValue(seen, 1);" = false := by kernel_rfl

theorem split_add : accepted "var seen = 0; var index = { valueOf: function() { seen +/**/= 1; return 0; } }; var buf = new ArrayBuffer(0); $DETACHBUFFER(buf); assert.throws(TypeError,function(){ new DataView(buf,index); }); assert.sameValue(seen, 1);" = false := by kernel_rfl

theorem early_return : accepted "var seen = 0; var index = { valueOf: function() { seen += 1; return\n0; } }; var buf = new ArrayBuffer(0); $DETACHBUFFER(buf); assert.throws(TypeError,function(){ new DataView(buf,index); }); assert.sameValue(seen, 1);" = false := by kernel_rfl

theorem shadowed_offset : accepted "var seen = 0; var seen = { valueOf: function() { seen += 1; return 0; } }; var buf = new ArrayBuffer(0); $DETACHBUFFER(buf); assert.throws(TypeError,function(){ new DataView(buf,index); }); assert.sameValue(seen, 1);" = false := by kernel_rfl

theorem wrong_buffer : accepted "var seen = 0; var index = { valueOf: function() { seen += 1; return 0; } }; var buf = new ArrayBuffer(0); $DETACHBUFFER(other); assert.throws(TypeError,function(){ new DataView(buf,index); }); assert.sameValue(seen, 1);" = false := by kernel_rfl

theorem shadow_assert : accepted "var assert = 0; var index = { valueOf: function() { seen += 1; return 0; } }; var buf = new ArrayBuffer(0); $DETACHBUFFER(buf); assert.throws(TypeError,function(){ new DataView(buf,index); }); assert.sameValue(seen, 1);" = false := by kernel_rfl

theorem wrong_increment : accepted "var seen = 0; var index = { valueOf: function() { other += 1; return 0; } }; var buf = new ArrayBuffer(0); $DETACHBUFFER(buf); assert.throws(TypeError,function(){ new DataView(buf,index); }); assert.sameValue(seen, 1);" = false := by kernel_rfl

theorem entry_argument : accepted "var seen = 0; var index = { valueOf: function() { seen += 1; return 0; } }; var buf = new ArrayBuffer(0); $DETACHBUFFER(buf); assert.throws(TypeError,function(){ new DataView(buf,seen); }); assert.sameValue(seen, 1);" = false := by kernel_rfl

theorem unexpected_observer : accepted "var seen = 0; var index = { valueOf: function() { seen += 1; return 0; } }; var buf = new ArrayBuffer(0); $DETACHBUFFER(buf); assert.throws(TypeError,function(){ new DataView(buf,index); }); assert.sameValue(index, 1);" = false := by kernel_rfl

theorem invalid_property : accepted "var buffer = new ArrayBuffer(6); var view = new DataView(buffer, 2); assert(Object.isExtensible(buffer)); Object.defineProperty(view, \"empty\", {}); assert(view.hasOwnProperty(\"empty\")); Object.defineProperty(view, \"item\", {value:\"initial\",enumerable:false,writable:true,configurable:true}); verifyProperty(view,\"item\",{writable:true,value:\"initial\",configurable:true,enumerable:false,});" = false := by kernel_rfl

theorem shadow_hasown : accepted "var buffer = new ArrayBuffer(6); var view = new DataView(buffer, 2); assert(Object.isExtensible(view)); Object.defineProperty(view, \"hasOwnProperty\", {}); assert(view.hasOwnProperty(\"empty\")); Object.defineProperty(view, \"item\", {value:\"initial\",enumerable:false,writable:true,configurable:true}); verifyProperty(view,\"item\",{writable:true,value:\"initial\",configurable:true,enumerable:false,});" = false := by kernel_rfl

theorem repeated_key : accepted "var buffer = new ArrayBuffer(6); var view = new DataView(buffer, 2); assert(Object.isExtensible(view)); Object.defineProperty(view, \"empty\", {}); assert(view.hasOwnProperty(\"empty\")); Object.defineProperty(view, \"empty\", {value:\"initial\",enumerable:false,writable:true,configurable:true}); verifyProperty(view,\"item\",{writable:true,value:\"initial\",configurable:true,enumerable:false,});" = false := by kernel_rfl

theorem wrong_descriptor : accepted "var buffer = new ArrayBuffer(6); var view = new DataView(buffer, 2); assert(Object.isExtensible(view)); Object.defineProperty(view, \"empty\", {}); assert(view.hasOwnProperty(\"empty\")); Object.defineProperty(view, \"item\", {value:\"initial\",enumerable:false,writable:true,configurable:true,get:undefined}); verifyProperty(view,\"item\",{writable:true,value:\"initial\",configurable:true,enumerable:false,});" = false := by kernel_rfl

theorem missing_comma : accepted "var buffer = new ArrayBuffer(6); var view = new DataView(buffer, 2); assert(Object.isExtensible(view)); Object.defineProperty(view, \"empty\", {}); assert(view.hasOwnProperty(\"empty\")); Object.defineProperty(view, \"item\", {value:\"initial\",enumerable:false writable:true,configurable:true}); verifyProperty(view,\"item\",{writable:true,value:\"initial\",configurable:true,enumerable:false,});" = false := by kernel_rfl

theorem duplicate_field : accepted "var buffer = new ArrayBuffer(6); var view = new DataView(buffer, 2); assert(Object.isExtensible(view)); Object.defineProperty(view, \"empty\", {}); assert(view.hasOwnProperty(\"empty\")); Object.defineProperty(view, \"item\", {value:\"initial\",enumerable:false,writable:true,configurable:true}); verifyProperty(view,\"item\",{writable:true,writable:true,value:\"initial\",configurable:true,enumerable:false,});" = false := by kernel_rfl

theorem terminal : accepted "var buffer = new ArrayBuffer(6); var view = new DataView(buffer, 2); assert(Object.isExtensible(view)); Object.defineProperty(view, \"empty\", {}); assert(view.hasOwnProperty(\"empty\")); Object.defineProperty(view, \"item\", {value:\"initial\",enumerable:false,writable:true,configurable:true}); verifyProperty(view,\"item\",{writable:true,value:\"initial\",configurable:true,enumerable:false,}); after();" = false := by kernel_rfl

end JsProof.Test262.DataViewHelpers.Boundary

#print axioms JsProof.Test262.DataViewHelpers.Boundary.constructor_target
#print axioms JsProof.Test262.DataViewHelpers.Boundary.constructor_guard
#print axioms JsProof.Test262.DataViewHelpers.Boundary.constructor_extra
#print axioms JsProof.Test262.DataViewHelpers.Boundary.shared_detach
#print axioms JsProof.Test262.DataViewHelpers.Boundary.bad_add
#print axioms JsProof.Test262.DataViewHelpers.Boundary.split_add
#print axioms JsProof.Test262.DataViewHelpers.Boundary.early_return
#print axioms JsProof.Test262.DataViewHelpers.Boundary.shadowed_offset
#print axioms JsProof.Test262.DataViewHelpers.Boundary.wrong_buffer
#print axioms JsProof.Test262.DataViewHelpers.Boundary.shadow_assert
#print axioms JsProof.Test262.DataViewHelpers.Boundary.wrong_increment
#print axioms JsProof.Test262.DataViewHelpers.Boundary.entry_argument
#print axioms JsProof.Test262.DataViewHelpers.Boundary.unexpected_observer
#print axioms JsProof.Test262.DataViewHelpers.Boundary.invalid_property
#print axioms JsProof.Test262.DataViewHelpers.Boundary.shadow_hasown
#print axioms JsProof.Test262.DataViewHelpers.Boundary.repeated_key
#print axioms JsProof.Test262.DataViewHelpers.Boundary.wrong_descriptor
#print axioms JsProof.Test262.DataViewHelpers.Boundary.missing_comma
#print axioms JsProof.Test262.DataViewHelpers.Boundary.duplicate_field
#print axioms JsProof.Test262.DataViewHelpers.Boundary.terminal
