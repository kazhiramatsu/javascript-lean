import Test262Setter
import Test262Reflexivity

/-! Parsed programs outside the closed evaluation domain. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SetterScripts.Unsupported

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem similar_intrinsic : checked r#"var obj={length:2};obj[1]=Eval;Object.defineProperty(obj,0,{get:function(){return 8;}});assert.sameValue(Array.prototype.lastIndexOf.call(obj,eval),1);"# = some false := by kernel_rfl

theorem getter_unbound : checked r#"var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return missing;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));"# = some false := by kernel_rfl

theorem setter_unbound : checked r#"var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){missing=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));"# = some false := by kernel_rfl

theorem receiver_missing : checked r#"var current=2;var obj={length:2};Object.defineProperty(missing,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));"# = some false := by kernel_rfl

theorem receiver_primitive : checked r#"var current=2;var obj=1;Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));"# = some false := by kernel_rfl

theorem pair_already_defined : checked r#"var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));"# = some false := by kernel_rfl

theorem bad_accessor_alias : checked r#"var current=2;var obj={1:0,length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));"# = some false := by kernel_rfl

theorem invalid_unbound_receiver : checked r#"var obj={length:2};missing[1]=eval;Object.defineProperty(obj,0,{get:function(){return 8;}});assert.sameValue(Array.prototype.lastIndexOf.call(obj,eval),1);"# = some false := by kernel_rfl

theorem hook_collision : checked r#"var valueOfAccessed=false;var toStringAccessed=false;var proto={valueOf:function(){valueOfAccessed=true;return 2;}};var Con=function(){};Con.prototype=proto;var child={toString:function(){return 2;}};Object.defineProperty(child,"toString",{value:function(){toStringAccessed=true;return "1";}});var data={0:2,1:5,length:child};function cb(x){return x===5;}assert(Array.prototype.some.call(data,cb));"# = some false := by kernel_rfl

theorem missing_method_owner : checked r#"var valueOfAccessed=false;var toStringAccessed=false;var proto={valueOf:function(){valueOfAccessed=true;return 2;}};var Con=function(){};Con.prototype=proto;var child=new Con();Object.defineProperty(absent,"toString",{value:function(){toStringAccessed=true;return "1";}});var data={0:2,1:5,length:child};function cb(x){return x===5;}assert(Array.prototype.some.call(data,cb));"# = some false := by kernel_rfl

theorem unknown_constructor : checked r#"var current=2;var obj=new Con();Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));"# = some false := by kernel_rfl

theorem no_assignment_target : checked r#"var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){missing[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,cb));"# = some false := by kernel_rfl

theorem non_callable_callback : checked r#"var current=2;var bad=1;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert(Array.prototype.some.call(obj,bad));"# = some false := by kernel_rfl

end JsProof.Test262.SetterScripts.Unsupported

#print axioms JsProof.Test262.SetterScripts.Unsupported.similar_intrinsic
#print axioms JsProof.Test262.SetterScripts.Unsupported.getter_unbound
#print axioms JsProof.Test262.SetterScripts.Unsupported.setter_unbound
#print axioms JsProof.Test262.SetterScripts.Unsupported.receiver_missing
#print axioms JsProof.Test262.SetterScripts.Unsupported.receiver_primitive
#print axioms JsProof.Test262.SetterScripts.Unsupported.pair_already_defined
#print axioms JsProof.Test262.SetterScripts.Unsupported.bad_accessor_alias
#print axioms JsProof.Test262.SetterScripts.Unsupported.invalid_unbound_receiver
#print axioms JsProof.Test262.SetterScripts.Unsupported.hook_collision
#print axioms JsProof.Test262.SetterScripts.Unsupported.missing_method_owner
#print axioms JsProof.Test262.SetterScripts.Unsupported.unknown_constructor
#print axioms JsProof.Test262.SetterScripts.Unsupported.no_assignment_target
#print axioms JsProof.Test262.SetterScripts.Unsupported.non_callable_callback
