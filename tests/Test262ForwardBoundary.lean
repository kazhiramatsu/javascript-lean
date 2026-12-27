import Test262Forward
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.ForwardScripts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem reserved_Array : accepted "var send=function(Array){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_Object : accepted "var send=function(Object){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_Reflect : accepted "var send=function(Reflect){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_JSON : accepted "var send=function(JSON){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_Infinity : accepted "var send=function(Infinity){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_NaN : accepted "var send=function(NaN){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_undefined : accepted "var send=function(undefined){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_Symbol : accepted "var send=function(Symbol){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_TypeError : accepted "var send=function(TypeError){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_Function : accepted "var send=function(Function){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_Promise : accepted "var send=function(Promise){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_assert : accepted "var send=function(assert){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_print : accepted "var send=function(print){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_verifyProperty : accepted "var send=function(verifyProperty){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_constructor : accepted "var send=function(constructor){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved___proto__ : accepted "var send=function(__proto__){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_toString : accepted "var send=function(toString){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_Test262Error : accepted "var send=function(Test262Error){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_arguments : accepted "var send=function(arguments){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_eval : accepted "var send=function(eval){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_cb : accepted "var send=function(cb){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_callbackfn : accepted "var send=function(callbackfn){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_foo : accepted "var send=function(foo){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem global_Array : accepted "var Array=2;var send=function(){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem global_assert : accepted "var assert=2;var send=function(){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem global_Object : accepted "var Object=2;var send=function(){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem global___proto__ : accepted "var __proto__=2;var send=function(){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem global_TypeError : accepted "var TypeError=2;var send=function(){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem global_callbackfn : accepted "var callbackfn=2;var send=function(){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem global_cb : accepted "var cb=2;var send=function(){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem global_foo : accepted "var foo=2;var send=function(){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem duplicate_formal : accepted "var send=function(p,p){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem wrapper_param : accepted "var send=function(send){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem invalid_formal : accepted "var send=function(p=2){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reassignment : accepted "var send=function(){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);send=3;" = false := by kernel_rfl

theorem extra_read : accepted "var leak=send;var send=function(){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem wrapper_redeclared : accepted "var send;var send=function(){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem reserved_wrapper : accepted "var foo=function(){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(foo(2),0);" = false := by kernel_rfl

theorem reserved_declaration : accepted "var predicate=function(){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(predicate(2),0);" = false := by kernel_rfl

theorem duplicate_call : accepted "var send=function(){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);send(3);" = false := by kernel_rfl

theorem missing_caller : accepted "var send=function(){return Array.prototype.indexOf.call(arguments,2);};" = false := by kernel_rfl

theorem return_line : accepted "var send=function(){return\nArray.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem return_block : accepted "var send=function(){return/*\r\n*/Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem captured_formal : accepted "var send=function(store){store=arguments;return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem captured_closure : accepted "var send=function(){callbackfn=arguments;return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem callee_lookup : accepted "var send=function(){return Array.prototype.indexOf.call(arguments,arguments.callee);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem unscoped_write : accepted "var send=function(){leak=2;return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem indexed_prototype : accepted "var send=function(){Object.prototype[0]=4;return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem assign_wrapper : accepted "var send=function(){send=arguments;return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem assign_constructor : accepted "var send=function(){foo=arguments;return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem non_numeric_edit : accepted "var send=function(){arguments.length=3;return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem invalid_index : accepted "var send=function(){arguments[4294967295]=1;return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem live_stack : accepted "var send=function(){return send(1);return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem local_shadows_arg : accepted "var route=function(flag){var flag=Array.prototype.map.call(arguments,cb);return flag.length===1;};assert(route(3));" = false := by kernel_rfl

theorem local_shadows_capture : accepted "var slot;var route=function(){slot=arguments;var slot=Array.prototype.map.call(arguments,cb);return slot.length===1;};assert(route(3));" = false := by kernel_rfl

theorem local_shadows_input : accepted "var key=2;var route=function(){var key=Array.prototype.map.call(arguments,cb,key);return key.length===1;};assert(route(3));" = false := by kernel_rfl

theorem formal_as_outer : accepted "var seen=0;var route=function(seen){Array.prototype.forEach.call(arguments,cb);return seen;};assert.sameValue(route(4),0);" = false := by kernel_rfl

theorem callback_formal_global : accepted "function cb(Array){return true;}var send=function(){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem callback_shadows_callback : accepted "function cb(callbackfn){return true;}var send=function(){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem strict_body : accepted "var send=function(){\"use strict\";return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);" = false := by kernel_rfl

theorem unsafe_trailing : accepted "var send=function(){return Array.prototype.indexOf.call(arguments,2);};assert.sameValue(send(2),0);@" = false := by kernel_rfl

end JsProof.Test262.ForwardScripts.Boundary

#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_Array
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_Object
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_Reflect
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_JSON
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_Infinity
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_NaN
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_undefined
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_Symbol
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_TypeError
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_Function
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_Promise
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_assert
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_print
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_verifyProperty
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_constructor
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved___proto__
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_toString
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_Test262Error
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_arguments
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_eval
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_cb
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_callbackfn
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_foo
#print axioms JsProof.Test262.ForwardScripts.Boundary.global_Array
#print axioms JsProof.Test262.ForwardScripts.Boundary.global_assert
#print axioms JsProof.Test262.ForwardScripts.Boundary.global_Object
#print axioms JsProof.Test262.ForwardScripts.Boundary.global___proto__
#print axioms JsProof.Test262.ForwardScripts.Boundary.global_TypeError
#print axioms JsProof.Test262.ForwardScripts.Boundary.global_callbackfn
#print axioms JsProof.Test262.ForwardScripts.Boundary.global_cb
#print axioms JsProof.Test262.ForwardScripts.Boundary.global_foo
#print axioms JsProof.Test262.ForwardScripts.Boundary.duplicate_formal
#print axioms JsProof.Test262.ForwardScripts.Boundary.wrapper_param
#print axioms JsProof.Test262.ForwardScripts.Boundary.invalid_formal
#print axioms JsProof.Test262.ForwardScripts.Boundary.reassignment
#print axioms JsProof.Test262.ForwardScripts.Boundary.extra_read
#print axioms JsProof.Test262.ForwardScripts.Boundary.wrapper_redeclared
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_wrapper
#print axioms JsProof.Test262.ForwardScripts.Boundary.reserved_declaration
#print axioms JsProof.Test262.ForwardScripts.Boundary.duplicate_call
#print axioms JsProof.Test262.ForwardScripts.Boundary.missing_caller
#print axioms JsProof.Test262.ForwardScripts.Boundary.return_line
#print axioms JsProof.Test262.ForwardScripts.Boundary.return_block
#print axioms JsProof.Test262.ForwardScripts.Boundary.captured_formal
#print axioms JsProof.Test262.ForwardScripts.Boundary.captured_closure
#print axioms JsProof.Test262.ForwardScripts.Boundary.callee_lookup
#print axioms JsProof.Test262.ForwardScripts.Boundary.unscoped_write
#print axioms JsProof.Test262.ForwardScripts.Boundary.indexed_prototype
#print axioms JsProof.Test262.ForwardScripts.Boundary.assign_wrapper
#print axioms JsProof.Test262.ForwardScripts.Boundary.assign_constructor
#print axioms JsProof.Test262.ForwardScripts.Boundary.non_numeric_edit
#print axioms JsProof.Test262.ForwardScripts.Boundary.invalid_index
#print axioms JsProof.Test262.ForwardScripts.Boundary.live_stack
#print axioms JsProof.Test262.ForwardScripts.Boundary.local_shadows_arg
#print axioms JsProof.Test262.ForwardScripts.Boundary.local_shadows_capture
#print axioms JsProof.Test262.ForwardScripts.Boundary.local_shadows_input
#print axioms JsProof.Test262.ForwardScripts.Boundary.formal_as_outer
#print axioms JsProof.Test262.ForwardScripts.Boundary.callback_formal_global
#print axioms JsProof.Test262.ForwardScripts.Boundary.callback_shadows_callback
#print axioms JsProof.Test262.ForwardScripts.Boundary.strict_body
#print axioms JsProof.Test262.ForwardScripts.Boundary.unsafe_trailing
