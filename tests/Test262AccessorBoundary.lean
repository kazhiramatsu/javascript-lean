import Test262Accessor
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.AccessorScripts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem reserved_Array : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(Array){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem reserved_Object : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(Object){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem reserved_Reflect : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(Reflect){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem reserved_assert : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(assert){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem reserved_RangeError : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(RangeError){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem reserved_TypeError : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(TypeError){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem reserved_Test262Error : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(Test262Error){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem reserved_NaN : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(NaN){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem reserved_Infinity : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(Infinity){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem reserved_eval : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(eval){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem reserved_undefined : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(undefined){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem reserved_Symbol : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(Symbol){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem reserved_arguments : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(arguments){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem reserved_constructor : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(constructor){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem reserved___proto__ : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(__proto__){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem reserved_verifyProperty : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(verifyProperty){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem reserved_cb : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(cb){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem reserved_callbackfn : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(callbackfn){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem reserved_Con : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(Con){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem global_array : accepted "var Array=[];var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem global_callback : accepted "var cb=[];var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem shadow_constructor : accepted "var Con=[];var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem duplicate_formal : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x,x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem getter_formal : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(item){return 3;}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem getter_arrow : accepted "var arr=[];Object.defineProperty(arr,0,{get:()=>{return 3;}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem getter_call : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return eval('3');}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem getter_formal_capture : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return arguments;}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem duplicate_descriptor : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 1;},get:function(){return 3;}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem mixed_descriptor : accepted "var arr=[];Object.defineProperty(arr,0,{value:3,get:function(){return 3;}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem shadowed_global : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){Object=3;return 3;}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem shadowed_intrinsic : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){Array.prototype.map=3;return 3;}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem call_shadow : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){cb=3;return 3;}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem getter_receiver_write : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){this[1]=2;return 3;}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem getter_line : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return\r\n3;}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem getter_block : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return/*\r*/3;}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem getter_throw_line : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){throw\nnew RangeError();}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem postfix_line : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){count\n++;return 3;}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem unbound_ctor : accepted "var arr=[];Con.prototype=arr;Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem repeated_ctor : accepted "var arr=[];var Con=function(){};var Con=function(){};Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem wrong_key : accepted "var arr=[];Object.defineProperty(arr,'constructor',{get:function(){return 3;}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem dynamic_key : accepted "var arr=[];Object.defineProperty(arr,idx,{get:function(){return 3;}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem unbound_key : accepted "var arr=[];Object.defineProperty(arr,length,{get:function(){return 3;}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem unsafe_integer : accepted "var arr=[];Object.defineProperty(arr,9007199254740993,{get:function(){return 3;}});function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem split_comparison : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x){return x > = 1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem split_comment : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x){return x >/**/= 1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem split_add : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x){x + = 1;return true;}assert(arr.every(cb));" = false := by kernel_rfl

theorem compound_amount : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x){amount+=2;return true;}assert(arr.every(cb));" = false := by kernel_rfl

theorem optional_access : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x){return x?.length;}assert(arr.every(cb));" = false := by kernel_rfl

theorem unsupported_rest : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(...x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem multi_effect_test : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x){return arr[0]>=1;}assert(arr.every(cb));" = false := by kernel_rfl

theorem malformed_end : accepted "var arr=[];Object.defineProperty(arr,0,{get:function(){return 3;}});function cb(x){return x>=1;}assert(arr.every(cb));@" = false := by kernel_rfl

theorem missing_definition : accepted "var arr=[];function cb(x){return x>=1;}assert(arr.every(cb));" = false := by kernel_rfl

end JsProof.Test262.AccessorScripts.Boundary

#print axioms JsProof.Test262.AccessorScripts.Boundary.reserved_Array
#print axioms JsProof.Test262.AccessorScripts.Boundary.reserved_Object
#print axioms JsProof.Test262.AccessorScripts.Boundary.reserved_Reflect
#print axioms JsProof.Test262.AccessorScripts.Boundary.reserved_assert
#print axioms JsProof.Test262.AccessorScripts.Boundary.reserved_RangeError
#print axioms JsProof.Test262.AccessorScripts.Boundary.reserved_TypeError
#print axioms JsProof.Test262.AccessorScripts.Boundary.reserved_Test262Error
#print axioms JsProof.Test262.AccessorScripts.Boundary.reserved_NaN
#print axioms JsProof.Test262.AccessorScripts.Boundary.reserved_Infinity
#print axioms JsProof.Test262.AccessorScripts.Boundary.reserved_eval
#print axioms JsProof.Test262.AccessorScripts.Boundary.reserved_undefined
#print axioms JsProof.Test262.AccessorScripts.Boundary.reserved_Symbol
#print axioms JsProof.Test262.AccessorScripts.Boundary.reserved_arguments
#print axioms JsProof.Test262.AccessorScripts.Boundary.reserved_constructor
#print axioms JsProof.Test262.AccessorScripts.Boundary.reserved___proto__
#print axioms JsProof.Test262.AccessorScripts.Boundary.reserved_verifyProperty
#print axioms JsProof.Test262.AccessorScripts.Boundary.reserved_cb
#print axioms JsProof.Test262.AccessorScripts.Boundary.reserved_callbackfn
#print axioms JsProof.Test262.AccessorScripts.Boundary.reserved_Con
#print axioms JsProof.Test262.AccessorScripts.Boundary.global_array
#print axioms JsProof.Test262.AccessorScripts.Boundary.global_callback
#print axioms JsProof.Test262.AccessorScripts.Boundary.shadow_constructor
#print axioms JsProof.Test262.AccessorScripts.Boundary.duplicate_formal
#print axioms JsProof.Test262.AccessorScripts.Boundary.getter_formal
#print axioms JsProof.Test262.AccessorScripts.Boundary.getter_arrow
#print axioms JsProof.Test262.AccessorScripts.Boundary.getter_call
#print axioms JsProof.Test262.AccessorScripts.Boundary.getter_formal_capture
#print axioms JsProof.Test262.AccessorScripts.Boundary.duplicate_descriptor
#print axioms JsProof.Test262.AccessorScripts.Boundary.mixed_descriptor
#print axioms JsProof.Test262.AccessorScripts.Boundary.shadowed_global
#print axioms JsProof.Test262.AccessorScripts.Boundary.shadowed_intrinsic
#print axioms JsProof.Test262.AccessorScripts.Boundary.call_shadow
#print axioms JsProof.Test262.AccessorScripts.Boundary.getter_receiver_write
#print axioms JsProof.Test262.AccessorScripts.Boundary.getter_line
#print axioms JsProof.Test262.AccessorScripts.Boundary.getter_block
#print axioms JsProof.Test262.AccessorScripts.Boundary.getter_throw_line
#print axioms JsProof.Test262.AccessorScripts.Boundary.postfix_line
#print axioms JsProof.Test262.AccessorScripts.Boundary.unbound_ctor
#print axioms JsProof.Test262.AccessorScripts.Boundary.repeated_ctor
#print axioms JsProof.Test262.AccessorScripts.Boundary.wrong_key
#print axioms JsProof.Test262.AccessorScripts.Boundary.dynamic_key
#print axioms JsProof.Test262.AccessorScripts.Boundary.unbound_key
#print axioms JsProof.Test262.AccessorScripts.Boundary.unsafe_integer
#print axioms JsProof.Test262.AccessorScripts.Boundary.split_comparison
#print axioms JsProof.Test262.AccessorScripts.Boundary.split_comment
#print axioms JsProof.Test262.AccessorScripts.Boundary.split_add
#print axioms JsProof.Test262.AccessorScripts.Boundary.compound_amount
#print axioms JsProof.Test262.AccessorScripts.Boundary.optional_access
#print axioms JsProof.Test262.AccessorScripts.Boundary.unsupported_rest
#print axioms JsProof.Test262.AccessorScripts.Boundary.multi_effect_test
#print axioms JsProof.Test262.AccessorScripts.Boundary.malformed_end
#print axioms JsProof.Test262.AccessorScripts.Boundary.missing_definition
