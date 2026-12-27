import Test262Setter
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SetterScripts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem forwarded_capture_right : checked r#"var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert.sameValue(Array.prototype.some.call(obj,cb),true);"# = some true := by kernel_rfl

theorem forwarded_capture_wrong : checked r#"var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert.sameValue(Array.prototype.some.call(obj,cb),false);"# = some false := by kernel_rfl

theorem outer_value_right : checked r#"var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}Array.prototype.some.call(obj,cb);assert.sameValue(current,13);"# = some true := by kernel_rfl

theorem outer_value_wrong : checked r#"var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}Array.prototype.some.call(obj,cb);assert.sameValue(current,2);"# = some false := by kernel_rfl

theorem array_length_growth_right : checked r#"var current=2;var obj=[];Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}var found=obj.some(cb);assert(found);assert.sameValue(obj.length,2);"# = some true := by kernel_rfl

theorem array_length_growth_wrong : checked r#"var current=2;var obj=[];Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}var found=obj.some(cb);assert(found);assert.sameValue(obj.length,1);"# = some false := by kernel_rfl

theorem short_circuit_before_get_right : checked r#"var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){return 2;}});function cb(x){return x===2;}assert(Array.prototype.some.call(obj,cb));assert.sameValue(current,2);"# = some true := by kernel_rfl

theorem short_circuit_before_get_wrong : checked r#"var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){return 2;}});function cb(x){return x===2;}assert(Array.prototype.some.call(obj,cb));assert.sameValue(current,13);"# = some false := by kernel_rfl

theorem inherited_setter_right : checked r#"var current=2;var parentNode={length:2};var Con=function(){};Con.prototype=parentNode;var obj=new Con();Object.defineProperty(parentNode,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}Array.prototype.some.call(obj,cb);assert.sameValue(current,13);"# = some true := by kernel_rfl

theorem inherited_setter_wrong : checked r#"var current=2;var parentNode={length:2};var Con=function(){};Con.prototype=parentNode;var obj=new Con();Object.defineProperty(parentNode,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}Array.prototype.some.call(obj,cb);assert.sameValue(current,2);"# = some false := by kernel_rfl

theorem inherited_getter_right : checked r#"var current=2;var parentNode={length:2};var Con=function(){};Con.prototype=parentNode;var obj=new Con();Object.defineProperty(parentNode,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(parentNode,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert.sameValue(Array.prototype.some.call(obj,cb),true);"# = some true := by kernel_rfl

theorem inherited_getter_wrong : checked r#"var current=2;var parentNode={length:2};var Con=function(){};Con.prototype=parentNode;var obj=new Con();Object.defineProperty(parentNode,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(parentNode,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}assert.sameValue(Array.prototype.some.call(obj,cb),false);"# = some false := by kernel_rfl

theorem two_stores_right : checked r#"var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=7;obj[1]=13;return 2;}});function cb(x){return x===13;}Array.prototype.some.call(obj,cb);assert.sameValue(current,13);"# = some true := by kernel_rfl

theorem two_stores_wrong : checked r#"var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=7;obj[1]=13;return 2;}});function cb(x){return x===13;}Array.prototype.some.call(obj,cb);assert.sameValue(current,7);"# = some false := by kernel_rfl

theorem different_capture_right : checked r#"var sink=1;var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){sink=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}Array.prototype.some.call(obj,cb);assert.sameValue(current,2);assert.sameValue(sink,13);"# = some true := by kernel_rfl

theorem different_capture_wrong : checked r#"var sink=1;var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){sink=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;return 2;}});function cb(x){return x===13;}Array.prototype.some.call(obj,cb);assert.sameValue(current,2);assert.sameValue(sink,2);"# = some false := by kernel_rfl

theorem getter_throws_after_capture_right : checked r#"var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;throw new Test262Error();}});function cb(x){return x===13;}assert.throws(Test262Error,function(){Array.prototype.some.call(obj,cb);});assert.sameValue(current,13);"# = some true := by kernel_rfl

theorem getter_throws_after_capture_wrong : checked r#"var current=2;var obj={length:2};Object.defineProperty(obj,1,{get:function(){return current;},set:function(next){current=next;},configurable:true});Object.defineProperty(obj,0,{get:function(){obj[1]=13;throw new Test262Error();}});function cb(x){return x===13;}assert.throws(Test262Error,function(){Array.prototype.some.call(obj,cb);});assert.sameValue(current,2);"# = some false := by kernel_rfl

theorem eval_is_value_right : checked r#"var obj={length:2};obj[1]=eval;Object.defineProperty(obj,0,{get:function(){return 8;}});assert.sameValue(Array.prototype.lastIndexOf.call(obj,eval),1);"# = some true := by kernel_rfl

theorem eval_is_value_wrong : checked r#"var obj={length:2};obj[1]=eval;Object.defineProperty(obj,0,{get:function(){return 8;}});assert.sameValue(Array.prototype.lastIndexOf.call(obj,eval),-1);"# = some false := by kernel_rfl

theorem intrinsics_distinct_right : checked r#"var obj={length:2};obj[1]=eval;Object.defineProperty(obj,0,{get:function(){return 8;}});assert.sameValue(Array.prototype.lastIndexOf.call(obj,Number),-1);"# = some true := by kernel_rfl

theorem intrinsics_distinct_wrong : checked r#"var obj={length:2};obj[1]=eval;Object.defineProperty(obj,0,{get:function(){return 8;}});assert.sameValue(Array.prototype.lastIndexOf.call(obj,Number),1);"# = some false := by kernel_rfl

theorem builtin_data_first_right : checked r#"Object.defineProperty(Array.prototype,"0",{get:function(){return 3;},configurable:true});assert.sameValue([Number].lastIndexOf(Number),0);"# = some true := by kernel_rfl

theorem builtin_data_first_wrong : checked r#"Object.defineProperty(Array.prototype,"0",{get:function(){return 3;},configurable:true});assert.sameValue([Number].lastIndexOf(Number),-1);"# = some false := by kernel_rfl

theorem opaque_array_right : checked r#"Object.defineProperty(Array.prototype,"0",{get:function(){return 3;},configurable:true});assert.sameValue([eval].indexOf(Number),-1);"# = some true := by kernel_rfl

theorem opaque_array_wrong : checked r#"Object.defineProperty(Array.prototype,"0",{get:function(){return 3;},configurable:true});assert.sameValue([eval].indexOf(Number),0);"# = some false := by kernel_rfl

theorem own_setter_hides_getter_right : checked r#"var dest={length:1};Object.defineProperty(Object.prototype,"0",{get:function(){return 7;},configurable:true});Object.defineProperty(dest,"0",{set:function(){}});assert(dest.hasOwnProperty(0));assert.sameValue(Array.prototype.lastIndexOf.call(dest,undefined),0);"# = some true := by kernel_rfl

theorem own_setter_hides_getter_wrong : checked r#"var dest={length:1};Object.defineProperty(Object.prototype,"0",{get:function(){return 7;},configurable:true});Object.defineProperty(dest,"0",{set:function(){}});assert(dest.hasOwnProperty(0));assert.sameValue(Array.prototype.lastIndexOf.call(dest,undefined),-1);"# = some false := by kernel_rfl

theorem constructor_chain_right : checked r#"var obj={length:2};Object.defineProperty(obj,"0",{get:function(){Object.defineProperty(Object.prototype,"1",{get:function(){return 5.25;},configurable:true});return 7;},configurable:true});function cb(x){return true;}var out=Array.prototype.filter.call(obj,cb);assert.sameValue(out.length,2);assert.sameValue(Array[1],5.25);"# = some true := by kernel_rfl

theorem constructor_chain_wrong : checked r#"var obj={length:2};Object.defineProperty(obj,"0",{get:function(){Object.defineProperty(Object.prototype,"1",{get:function(){return 5.25;},configurable:true});return 7;},configurable:true});function cb(x){return true;}var out=Array.prototype.filter.call(obj,cb);assert.sameValue(out.length,2);assert.sameValue(Array[1],7);"# = some false := by kernel_rfl

theorem inherited_element_right : checked r#"var obj={length:2};Object.defineProperty(obj,"0",{get:function(){Object.defineProperty(Object.prototype,"1",{get:function(){return 5.25;},configurable:true});return 7;},configurable:true});function cb(x){return true;}var out=Array.prototype.filter.call(obj,cb);assert.sameValue(out.length,2);assert.sameValue(Array[1],5.25);assert.sameValue(out[1],5.25);"# = some true := by kernel_rfl

theorem inherited_element_wrong : checked r#"var obj={length:2};Object.defineProperty(obj,"0",{get:function(){Object.defineProperty(Object.prototype,"1",{get:function(){return 5.25;},configurable:true});return 7;},configurable:true});function cb(x){return true;}var out=Array.prototype.filter.call(obj,cb);assert.sameValue(out.length,2);assert.sameValue(Array[1],5.25);assert.sameValue(out[1],7);"# = some false := by kernel_rfl

theorem length_hook_first_right : checked r#"var valueOfAccessed=false;var toStringAccessed=false;var proto={valueOf:function(){valueOfAccessed=true;return 2;}};var Con=function(){};Con.prototype=proto;var child=new Con();Object.defineProperty(child,"toString",{value:function(){toStringAccessed=true;return "1";}});var data={0:2,1:5,length:child};function cb(x){return x===5;}assert.sameValue(Array.prototype.some.call(data,cb),true);"# = some true := by kernel_rfl

theorem length_hook_first_wrong : checked r#"var valueOfAccessed=false;var toStringAccessed=false;var proto={valueOf:function(){valueOfAccessed=true;return 2;}};var Con=function(){};Con.prototype=proto;var child=new Con();Object.defineProperty(child,"toString",{value:function(){toStringAccessed=true;return "1";}});var data={0:2,1:5,length:child};function cb(x){return x===5;}assert.sameValue(Array.prototype.some.call(data,cb),false);"# = some false := by kernel_rfl

theorem inherited_method_used_right : checked r#"var valueOfAccessed=false;var toStringAccessed=false;var proto={valueOf:function(){valueOfAccessed=true;return 2;}};var Con=function(){};Con.prototype=proto;var child=new Con();Object.defineProperty(child,"toString",{value:function(){toStringAccessed=true;return "1";}});var data={0:2,1:5,length:child};function cb(x){return x===5;}assert(Array.prototype.some.call(data,cb));assert.sameValue(valueOfAccessed,true);"# = some true := by kernel_rfl

theorem inherited_method_used_wrong : checked r#"var valueOfAccessed=false;var toStringAccessed=false;var proto={valueOf:function(){valueOfAccessed=true;return 2;}};var Con=function(){};Con.prototype=proto;var child=new Con();Object.defineProperty(child,"toString",{value:function(){toStringAccessed=true;return "1";}});var data={0:2,1:5,length:child};function cb(x){return x===5;}assert(Array.prototype.some.call(data,cb));assert.sameValue(valueOfAccessed,false);"# = some false := by kernel_rfl

theorem fallback_skipped_right : checked r#"var valueOfAccessed=false;var toStringAccessed=false;var proto={valueOf:function(){valueOfAccessed=true;return 2;}};var Con=function(){};Con.prototype=proto;var child=new Con();Object.defineProperty(child,"toString",{value:function(){toStringAccessed=true;return "1";}});var data={0:2,1:5,length:child};function cb(x){return x===5;}assert(Array.prototype.some.call(data,cb));assert.sameValue(toStringAccessed,false);"# = some true := by kernel_rfl

theorem fallback_skipped_wrong : checked r#"var valueOfAccessed=false;var toStringAccessed=false;var proto={valueOf:function(){valueOfAccessed=true;return 2;}};var Con=function(){};Con.prototype=proto;var child=new Con();Object.defineProperty(child,"toString",{value:function(){toStringAccessed=true;return "1";}});var data={0:2,1:5,length:child};function cb(x){return x===5;}assert(Array.prototype.some.call(data,cb));assert.sameValue(toStringAccessed,true);"# = some false := by kernel_rfl

theorem own_value_of_right : checked r#"var valueOfAccessed=false;var toStringAccessed=false;var child={};Object.defineProperty(child,"valueOf",{value:function(){toStringAccessed=true;return 2;}});var data={0:2,1:5,length:child};function cb(x){return x===5;}assert.sameValue(Array.prototype.some.call(data,cb),true);"# = some true := by kernel_rfl

theorem own_value_of_wrong : checked r#"var valueOfAccessed=false;var toStringAccessed=false;var child={};Object.defineProperty(child,"valueOf",{value:function(){toStringAccessed=true;return 2;}});var data={0:2,1:5,length:child};function cb(x){return x===5;}assert.sameValue(Array.prototype.some.call(data,cb),false);"# = some false := by kernel_rfl

end JsProof.Test262.SetterScripts.Controls

#print axioms JsProof.Test262.SetterScripts.Controls.forwarded_capture_right
#print axioms JsProof.Test262.SetterScripts.Controls.forwarded_capture_wrong
#print axioms JsProof.Test262.SetterScripts.Controls.outer_value_right
#print axioms JsProof.Test262.SetterScripts.Controls.outer_value_wrong
#print axioms JsProof.Test262.SetterScripts.Controls.array_length_growth_right
#print axioms JsProof.Test262.SetterScripts.Controls.array_length_growth_wrong
#print axioms JsProof.Test262.SetterScripts.Controls.short_circuit_before_get_right
#print axioms JsProof.Test262.SetterScripts.Controls.short_circuit_before_get_wrong
#print axioms JsProof.Test262.SetterScripts.Controls.inherited_setter_right
#print axioms JsProof.Test262.SetterScripts.Controls.inherited_setter_wrong
#print axioms JsProof.Test262.SetterScripts.Controls.inherited_getter_right
#print axioms JsProof.Test262.SetterScripts.Controls.inherited_getter_wrong
#print axioms JsProof.Test262.SetterScripts.Controls.two_stores_right
#print axioms JsProof.Test262.SetterScripts.Controls.two_stores_wrong
#print axioms JsProof.Test262.SetterScripts.Controls.different_capture_right
#print axioms JsProof.Test262.SetterScripts.Controls.different_capture_wrong
#print axioms JsProof.Test262.SetterScripts.Controls.getter_throws_after_capture_right
#print axioms JsProof.Test262.SetterScripts.Controls.getter_throws_after_capture_wrong
#print axioms JsProof.Test262.SetterScripts.Controls.eval_is_value_right
#print axioms JsProof.Test262.SetterScripts.Controls.eval_is_value_wrong
#print axioms JsProof.Test262.SetterScripts.Controls.intrinsics_distinct_right
#print axioms JsProof.Test262.SetterScripts.Controls.intrinsics_distinct_wrong
#print axioms JsProof.Test262.SetterScripts.Controls.builtin_data_first_right
#print axioms JsProof.Test262.SetterScripts.Controls.builtin_data_first_wrong
#print axioms JsProof.Test262.SetterScripts.Controls.opaque_array_right
#print axioms JsProof.Test262.SetterScripts.Controls.opaque_array_wrong
#print axioms JsProof.Test262.SetterScripts.Controls.own_setter_hides_getter_right
#print axioms JsProof.Test262.SetterScripts.Controls.own_setter_hides_getter_wrong
#print axioms JsProof.Test262.SetterScripts.Controls.constructor_chain_right
#print axioms JsProof.Test262.SetterScripts.Controls.constructor_chain_wrong
#print axioms JsProof.Test262.SetterScripts.Controls.inherited_element_right
#print axioms JsProof.Test262.SetterScripts.Controls.inherited_element_wrong
#print axioms JsProof.Test262.SetterScripts.Controls.length_hook_first_right
#print axioms JsProof.Test262.SetterScripts.Controls.length_hook_first_wrong
#print axioms JsProof.Test262.SetterScripts.Controls.inherited_method_used_right
#print axioms JsProof.Test262.SetterScripts.Controls.inherited_method_used_wrong
#print axioms JsProof.Test262.SetterScripts.Controls.fallback_skipped_right
#print axioms JsProof.Test262.SetterScripts.Controls.fallback_skipped_wrong
#print axioms JsProof.Test262.SetterScripts.Controls.own_value_of_right
#print axioms JsProof.Test262.SetterScripts.Controls.own_value_of_wrong
