import Test262DataViewConstruct
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.DataViewConstruct.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem shadow_target : accepted "var block = new ArrayBuffer(4); function block() {} var own = {}; Fresh.prototype = own; var got = Reflect.construct(DataView, [block, 2], Fresh); assert.sameValue(got.constructor, Object); assert.sameValue(Object.getPrototypeOf(got), own);" = false := by kernel_rfl

theorem shadow_lexical : accepted "let make = Object.defineProperty(function(){}.bind(), \"prototype\", { get() { throw new Test262Error(\"not reached\"); } }); let block = new ArrayBuffer(3); let block = 4; assert.throws(RangeError, () => { Reflect.construct(DataView, [block, off], make); });" = false := by kernel_rfl

theorem shadow_intrinsic : accepted "var block = new ArrayBuffer(4); function DataView() {} var own = {}; Fresh.prototype = own; var got = Reflect.construct(DataView, [block, 2], Fresh); assert.sameValue(got.constructor, Object); assert.sameValue(Object.getPrototypeOf(got), own);" = false := by kernel_rfl

theorem shadow_prototype : accepted "var block = new ArrayBuffer(4); function Fresh() {} var Fresh = {}; Fresh.prototype = own; var got = Reflect.construct(DataView, [block, 2], Fresh); assert.sameValue(got.constructor, Object); assert.sameValue(Object.getPrototypeOf(got), own);" = false := by kernel_rfl

theorem shadow_catch : accepted "assert.sameValue(typeof ArrayBuffer.prototype.resize,\"function\"); var block=new ArrayBuffer(5,{maxByteLength:9}); var want; var make = function(){}.bind(null); Object.defineProperty(make,\"prototype\",{get:function(){ try { block.resize(3); want=RangeError; } catch (tag) { want=null; } }}); var tag=null; try { Reflect.construct(DataView,[block,2,2],make); } catch(tag) { tag=tag.constructor; } assert.sameValue(tag,want);" = false := by kernel_rfl

theorem shadow_expected : accepted "assert.sameValue(typeof ArrayBuffer.prototype.resize,\"function\"); var block=new ArrayBuffer(5,{maxByteLength:9}); var want; var make = function(){}.bind(null); Object.defineProperty(make,\"prototype\",{get:function(){ try { block.resize(3); want=RangeError; } catch (want) { want=null; } }}); var tag=null; try { Reflect.construct(DataView,[block,2,2],make); } catch(e) { tag=e.constructor; } assert.sameValue(tag,want);" = false := by kernel_rfl

theorem shadow_called : accepted "var block = new ArrayBuffer(4); var touched = false; var touched = {valueOf(){ touched=true; return 2; }}; var make = function(){}.bind(); Object.defineProperty(make,\"prototype\",{ get() { $DETACHBUFFER(block); return DataView.prototype; }}); assert.throws(TypeError,function(){ Reflect.construct(DataView,[block,idx],make); }); assert.sameValue(touched,true);" = false := by kernel_rfl

theorem other_offset : accepted "var block = new ArrayBuffer(4); var touched = false; var idx = {valueOf(){ touched=true; return 2; }}; var make = function(){}.bind(); Object.defineProperty(make,\"prototype\",{ get() { $DETACHBUFFER(block); return DataView.prototype; }}); assert.throws(TypeError,function(){ Reflect.construct(DataView,[block,off],make); }); assert.sameValue(touched,true);" = false := by kernel_rfl

theorem other_object : accepted "var block = new ArrayBuffer(4); function Fresh() {} var own = {}; Fresh.prototype = own; var got = Reflect.construct(DataView, [block, 2], Fresh); assert.sameValue(got.constructor, Object); assert.sameValue(Object.getPrototypeOf(got), got);" = false := by kernel_rfl

theorem other_resize : accepted "assert.sameValue(typeof ArrayBuffer.prototype.resize,\"function\"); var block=new ArrayBuffer(5,{maxByteLength:9}); var want; var make = function(){}.bind(null); Object.defineProperty(make,\"prototype\",{get:function(){ try { another.resize(9); want=7; } catch (tag) { want=3; } }}); var got=Reflect.construct(DataView,[block,2],make); assert.sameValue(got.constructor,DataView); assert.sameValue(got.byteLength,want);" = false := by kernel_rfl

theorem other_argument : accepted "var block = new ArrayBuffer(4); var make = function(){}.bind(null); Object.defineProperty(make,\"prototype\",{ get() { throw new Test262Error(); } }); assert.throws(Test262Error, function() { Reflect.construct(DataView,[other,1,3],make); });" = false := by kernel_rfl

theorem not_bound : accepted "var block = new ArrayBuffer(4); var make = function(){}; Object.defineProperty(make,\"prototype\",{ get() { throw new Test262Error(); } }); assert.throws(Test262Error, function() { Reflect.construct(DataView,[block,1,3],make); });" = false := by kernel_rfl

theorem wrong_define : accepted "var block = new ArrayBuffer(4); var make = function(){}.bind(null); Object.defineProperty(other,\"prototype\",{ get() { throw new Test262Error(); } }); assert.throws(Test262Error, function() { Reflect.construct(DataView,[block,1,3],make); });" = false := by kernel_rfl

theorem other_new_target : accepted "var block = new ArrayBuffer(4); var make = function(){}.bind(null); Object.defineProperty(make,\"prototype\",{ get() { throw new Test262Error(); } }); assert.throws(Test262Error, function() { Reflect.construct(DataView,[block,1,3],other); });" = false := by kernel_rfl

theorem wrong_descriptor : accepted "var block = new ArrayBuffer(4); var make = function(){}.bind(null); Object.defineProperty(make,\"constructor\",{ get() { throw new Test262Error(); } }); assert.throws(Test262Error, function() { Reflect.construct(DataView,[block,1,3],make); });" = false := by kernel_rfl

theorem ignored_effect : accepted "var block = new ArrayBuffer(4); var make = function(){}.bind(null); Object.defineProperty(make,\"prototype\",{ get() { side(); throw new Test262Error(); } }); assert.throws(Test262Error, function() { Reflect.construct(DataView,[block,1,3],make); });" = false := by kernel_rfl

theorem restricted_return : accepted "var block = new ArrayBuffer(4); var touched = false; var idx = {valueOf(){ touched=true; return\n2; }}; var make = function(){}.bind(); Object.defineProperty(make,\"prototype\",{ get() { $DETACHBUFFER(block); return DataView.prototype; }}); assert.throws(TypeError,function(){ Reflect.construct(DataView,[block,idx],make); }); assert.sameValue(touched,true);" = false := by kernel_rfl

theorem restricted_throw : accepted "let make = Object.defineProperty(function(){}.bind(), \"prototype\", { get() { throw\r\nnew Test262Error(\"not reached\"); } }); let block = new ArrayBuffer(3); let off = 4; assert.throws(RangeError, () => { Reflect.construct(DataView, [block, off], make); });" = false := by kernel_rfl

theorem arrow_newline : accepted "let make = Object.defineProperty(function(){}.bind(), \"prototype\", { get() { throw new Test262Error(\"not reached\"); } }); let block = new ArrayBuffer(3); let off = 4; assert.throws(RangeError, ()\n=> { Reflect.construct(DataView, [block, off], make); });" = false := by kernel_rfl

theorem invalid_arrow : accepted "let make = Object.defineProperty(function(){}.bind(), \"prototype\", { get() { throw new Test262Error(\"not reached\"); } }); let block = new ArrayBuffer(3); let off = 4; assert.throws(RangeError, () = > { Reflect.construct(DataView, [block, off], make); });" = false := by kernel_rfl

theorem trailing_statement : accepted "let make = Object.defineProperty(function(){}.bind(), \"prototype\", { get() { throw new Test262Error(\"not reached\"); } }); let block = new ArrayBuffer(3); let off = 4; assert.throws(RangeError, () => { Reflect.construct(DataView, [block, off], make); }); more();" = false := by kernel_rfl

end JsProof.Test262.DataViewConstruct.Boundary

#print axioms JsProof.Test262.DataViewConstruct.Boundary.shadow_target
#print axioms JsProof.Test262.DataViewConstruct.Boundary.shadow_lexical
#print axioms JsProof.Test262.DataViewConstruct.Boundary.shadow_intrinsic
#print axioms JsProof.Test262.DataViewConstruct.Boundary.shadow_prototype
#print axioms JsProof.Test262.DataViewConstruct.Boundary.shadow_catch
#print axioms JsProof.Test262.DataViewConstruct.Boundary.shadow_expected
#print axioms JsProof.Test262.DataViewConstruct.Boundary.shadow_called
#print axioms JsProof.Test262.DataViewConstruct.Boundary.other_offset
#print axioms JsProof.Test262.DataViewConstruct.Boundary.other_object
#print axioms JsProof.Test262.DataViewConstruct.Boundary.other_resize
#print axioms JsProof.Test262.DataViewConstruct.Boundary.other_argument
#print axioms JsProof.Test262.DataViewConstruct.Boundary.not_bound
#print axioms JsProof.Test262.DataViewConstruct.Boundary.wrong_define
#print axioms JsProof.Test262.DataViewConstruct.Boundary.other_new_target
#print axioms JsProof.Test262.DataViewConstruct.Boundary.wrong_descriptor
#print axioms JsProof.Test262.DataViewConstruct.Boundary.ignored_effect
#print axioms JsProof.Test262.DataViewConstruct.Boundary.restricted_return
#print axioms JsProof.Test262.DataViewConstruct.Boundary.restricted_throw
#print axioms JsProof.Test262.DataViewConstruct.Boundary.arrow_newline
#print axioms JsProof.Test262.DataViewConstruct.Boundary.invalid_arrow
#print axioms JsProof.Test262.DataViewConstruct.Boundary.trailing_statement
