import Test262Setter
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.SetterScripts.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem setter_shadow : accepted "var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){next=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));" = false := by kernel_rfl

theorem setter_alternative_rhs : accepted "var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=1;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));" = false := by kernel_rfl

theorem setter_two_formals : accepted "var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next,spare){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));" = false := by kernel_rfl

theorem setter_empty : accepted "var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));" = false := by kernel_rfl

theorem getter_computation : accepted "var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current+1;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));" = false := by kernel_rfl

theorem invalid_attribute : accepted "var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},writable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));" = false := by kernel_rfl

theorem duplicate_configurable : accepted "var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true,configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));" = false := by kernel_rfl

theorem setter_direct_eval : accepted "var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){eval(next);},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));" = false := by kernel_rfl

theorem dynamic_eval : accepted "var obj={length:2};obj[1]=eval('1');Object.defineProperty(obj,0,{get:function(){return 8;}});assert.sameValue(Array.prototype.lastIndexOf.call(obj,eval),1);" = false := by kernel_rfl

theorem dynamic_number : accepted "var obj={length:2};obj[1]=Number(1);Object.defineProperty(obj,0,{get:function(){return 8;}});assert.sameValue(Array.prototype.lastIndexOf.call(obj,eval),1);" = false := by kernel_rfl

theorem computed_search_call : accepted "var obj={length:2};obj[1]=eval;Object.defineProperty(obj,0,{get:function(){return 8;}});assert.sameValue(Array.prototype.lastIndexOf.call(obj,eval(0)),1);" = false := by kernel_rfl

theorem shadowed_eval : accepted "var eval=2;var obj={length:2};obj[1]=eval;Object.defineProperty(obj,0,{get:function(){return 8;}});assert.sameValue(Array.prototype.lastIndexOf.call(obj,eval),1);" = false := by kernel_rfl

theorem shadowed_number : accepted "var Number=2;var obj={length:2};obj[1]=eval;Object.defineProperty(obj,0,{get:function(){return 8;}});assert.sameValue(Array.prototype.lastIndexOf.call(obj,eval),1);" = false := by kernel_rfl

theorem hook_accessor : accepted "var valueOfAccessed=false;var toStringAccessed=false;var proto={valueOf:function(){valueOfAccessed=true;return 2;}};var Con=function(){};Con.prototype=proto;var child=new Con();Object.defineProperty(child,\"toString\",{set:function(){toStringAccessed=true;return \"1\";}});var data={0:2,1:5,length:child};function cb(x){return x===5;}assert(Array.prototype.some.call(data,cb));" = false := by kernel_rfl

theorem hook_flags : accepted "var valueOfAccessed=false;var toStringAccessed=false;var proto={valueOf:function(){valueOfAccessed=true;return 2;}};var Con=function(){};Con.prototype=proto;var child=new Con();Object.defineProperty(child,\"toString\",{writable:true,value:function(){toStringAccessed=true;return \"1\";}});var data={0:2,1:5,length:child};function cb(x){return x===5;}assert(Array.prototype.some.call(data,cb));" = false := by kernel_rfl

theorem mixed_methods : accepted "var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));assert.sameValue(Array.prototype.lastIndexOf.call(obj,13),1);" = false := by kernel_rfl

theorem reserved_capture : accepted "var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){Array=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));" = false := by kernel_rfl

theorem reserved_formal : accepted "var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(arguments){current=arguments;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));" = false := by kernel_rfl

theorem reserved_callback : accepted "var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(eval){return x===13;}assert(Array.prototype.some.call(obj,cb));" = false := by kernel_rfl

theorem source_after_completion : accepted "var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));bad();" = false := by kernel_rfl

theorem after_throw_newline : accepted "var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;throw\nnew Test262Error();}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));" = false := by kernel_rfl

theorem getter_return_newline : accepted "var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return\ncurrent;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));" = false := by kernel_rfl

theorem no_assertion : accepted "var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}Array.prototype.some.call(obj,cb);" = false := by kernel_rfl

theorem no_calls : accepted "var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});assert.sameValue(current,2);" = false := by kernel_rfl

theorem no_feature : accepted "assert.sameValue([Number].lastIndexOf(Number),0);" = false := by kernel_rfl

theorem mixed_bad_receiver : accepted "var obj={length:2};Object.defineProperty(obj,\"0\",{get:function(){Object.defineProperty(Object.prototype,\"1\",{get:function(){return 5.25;},configurable:true});return 7;},configurable:true});function cb(x){return true;}var out=Array.prototype.filter.call(obj,cb);assert.sameValue(out.length,2);assert.sameValue(Array.length,1);" = false := by kernel_rfl

theorem array_not_element : accepted "var obj={length:2};Object.defineProperty(obj,\"0\",{get:function(){Object.defineProperty(Object.prototype,\"1\",{get:function(){return 5.25;},configurable:true});return 7;},configurable:true});function cb(x){return true;}var out=Array.prototype.filter.call(obj,cb);assert.sameValue(out.length,2);assert.sameValue(Array['length'],1);" = false := by kernel_rfl

theorem constructor_alias : accepted "var Con=function(){};var Con=function(){};var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));" = false := by kernel_rfl

end JsProof.Test262.SetterScripts.Boundary

#print axioms JsProof.Test262.SetterScripts.Boundary.setter_shadow
#print axioms JsProof.Test262.SetterScripts.Boundary.setter_alternative_rhs
#print axioms JsProof.Test262.SetterScripts.Boundary.setter_two_formals
#print axioms JsProof.Test262.SetterScripts.Boundary.setter_empty
#print axioms JsProof.Test262.SetterScripts.Boundary.getter_computation
#print axioms JsProof.Test262.SetterScripts.Boundary.invalid_attribute
#print axioms JsProof.Test262.SetterScripts.Boundary.duplicate_configurable
#print axioms JsProof.Test262.SetterScripts.Boundary.setter_direct_eval
#print axioms JsProof.Test262.SetterScripts.Boundary.dynamic_eval
#print axioms JsProof.Test262.SetterScripts.Boundary.dynamic_number
#print axioms JsProof.Test262.SetterScripts.Boundary.computed_search_call
#print axioms JsProof.Test262.SetterScripts.Boundary.shadowed_eval
#print axioms JsProof.Test262.SetterScripts.Boundary.shadowed_number
#print axioms JsProof.Test262.SetterScripts.Boundary.hook_accessor
#print axioms JsProof.Test262.SetterScripts.Boundary.hook_flags
#print axioms JsProof.Test262.SetterScripts.Boundary.mixed_methods
#print axioms JsProof.Test262.SetterScripts.Boundary.reserved_capture
#print axioms JsProof.Test262.SetterScripts.Boundary.reserved_formal
#print axioms JsProof.Test262.SetterScripts.Boundary.reserved_callback
#print axioms JsProof.Test262.SetterScripts.Boundary.source_after_completion
#print axioms JsProof.Test262.SetterScripts.Boundary.after_throw_newline
#print axioms JsProof.Test262.SetterScripts.Boundary.getter_return_newline
#print axioms JsProof.Test262.SetterScripts.Boundary.no_assertion
#print axioms JsProof.Test262.SetterScripts.Boundary.no_calls
#print axioms JsProof.Test262.SetterScripts.Boundary.no_feature
#print axioms JsProof.Test262.SetterScripts.Boundary.mixed_bad_receiver
#print axioms JsProof.Test262.SetterScripts.Boundary.array_not_element
#print axioms JsProof.Test262.SetterScripts.Boundary.constructor_alias
