import Test262Accessor
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AccessorScripts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem inherited_receiver_right : checked r#"var base={length:1};Object.defineProperty(base,0,{get:function(){return this;}});var Con=function(){};Con.prototype=base;var child=new Con();function cb(x){return x===child;}assert.sameValue(Array.prototype.every.call(child,cb),true);"# = some true := by kernel_rfl

theorem inherited_receiver_wrong : checked r#"var base={length:1};Object.defineProperty(base,0,{get:function(){return this;}});var Con=function(){};Con.prototype=base;var child=new Con();function cb(x){return x===child;}assert.sameValue(Array.prototype.every.call(child,cb),false);"# = some false := by kernel_rfl

theorem own_shadows_prototype_right : checked r#"var base={length:1};var visits=0;Object.defineProperty(base,0,{get:function(){visits++;return 9;}});var Con=function(){};Con.prototype=base;var receiver=new Con();Object.defineProperty(receiver,0,{get:function(){return 7;}});function cb(item){return item;}var out=Array.prototype.map.call(receiver,cb);assert.sameValue(out[0],7);assert.sameValue(visits,0);"# = some true := by kernel_rfl

theorem own_shadows_prototype_wrong : checked r#"var base={length:1};var visits=0;Object.defineProperty(base,0,{get:function(){visits++;return 9;}});var Con=function(){};Con.prototype=base;var receiver=new Con();Object.defineProperty(receiver,0,{get:function(){return 7;}});function cb(item){return item;}var out=Array.prototype.map.call(receiver,cb);assert.sameValue(out[0],7);assert.sameValue(visits,1);"# = some false := by kernel_rfl

theorem setter_only_right : checked r#"var obj={length:1};Object.defineProperty(obj,0,{set:function(){}});function cb(item){return item===undefined;}var out=Array.prototype.map.call(obj,cb);assert.sameValue(out.hasOwnProperty(0),true);assert.sameValue(out[0],true);"# = some true := by kernel_rfl

theorem setter_only_wrong : checked r#"var obj={length:1};Object.defineProperty(obj,0,{set:function(){}});function cb(item){return item===undefined;}var out=Array.prototype.map.call(obj,cb);assert.sameValue(out.hasOwnProperty(0),true);assert.sameValue(out[0],false);"# = some false := by kernel_rfl

theorem setter_length_right : checked r#"var hits=0;var obj={0:4};Object.defineProperty(obj,'length',{set:function(){}});function cb(item){hits++;return item;}var reduced=Array.prototype.reduceRight.call(obj,cb,8);assert.sameValue(reduced,8);assert.sameValue(hits,0);"# = some true := by kernel_rfl

theorem setter_length_wrong : checked r#"var hits=0;var obj={0:4};Object.defineProperty(obj,'length',{set:function(){}});function cb(item){hits++;return item;}var reduced=Array.prototype.reduceRight.call(obj,cb,8);assert.sameValue(reduced,8);assert.sameValue(hits,1);"# = some false := by kernel_rfl

theorem unvisited_hole_right : checked r#"var hits=0;var obj={length:3};Object.defineProperty(obj,2,{get:function(){return 4;}});function cb(item){hits++;return item;}Array.prototype.forEach.call(obj,cb);assert.sameValue(hits,1);"# = some true := by kernel_rfl

theorem unvisited_hole_wrong : checked r#"var hits=0;var obj={length:3};Object.defineProperty(obj,2,{get:function(){return 4;}});function cb(item){hits++;return item;}Array.prototype.forEach.call(obj,cb);assert.sameValue(hits,3);"# = some false := by kernel_rfl

theorem visited_hole_right : checked r#"var hits=0;var obj={length:3};Object.defineProperty(obj,2,{get:function(){return 4;}});function cb(item){hits++;return false;}Array.prototype.find.call(obj,cb);assert.sameValue(hits,3);"# = some true := by kernel_rfl

theorem visited_hole_wrong : checked r#"var hits=0;var obj={length:3};Object.defineProperty(obj,2,{get:function(){return 4;}});function cb(item){hits++;return false;}Array.prototype.find.call(obj,cb);assert.sameValue(hits,1);"# = some false := by kernel_rfl

theorem callback_validation_right : checked r#"var seen=0;var obj={};Object.defineProperty(obj,'length',{get:function(){seen++;return 1;}});Object.defineProperty(obj,'0',{get:function(){seen++;return 8;}});assert.throws(TypeError,function(){Array.prototype.map.call(obj);});assert.sameValue(seen,1);"# = some true := by kernel_rfl

theorem callback_validation_wrong : checked r#"var seen=0;var obj={};Object.defineProperty(obj,'length',{get:function(){seen++;return 1;}});Object.defineProperty(obj,'0',{get:function(){seen++;return 8;}});assert.throws(TypeError,function(){Array.prototype.map.call(obj);});assert.sameValue(seen,2);"# = some false := by kernel_rfl

theorem length_before_validation_right : checked r#"var seen=0;var obj={};Object.defineProperty(obj,'length',{get:function(){seen++;throw new RangeError();}});assert.throws(RangeError,function(){Array.prototype.filter.call(obj);});assert.sameValue(seen,1);"# = some true := by kernel_rfl

theorem length_before_validation_wrong : checked r#"var seen=0;var obj={};Object.defineProperty(obj,'length',{get:function(){seen++;throw new RangeError();}});assert.throws(TypeError,function(){Array.prototype.filter.call(obj);});assert.sameValue(seen,1);"# = some false := by kernel_rfl

theorem partial_throw_right : checked r#"var counter=0;var marker=0;var arr=[7,8,9];Object.defineProperty(arr,1,{get:function(){marker=3;throw new RangeError();}});function cb(x){counter++;return x;}assert.throws(RangeError,function(){arr.map(cb);});assert.sameValue(counter,1);assert.sameValue(marker,3);"# = some true := by kernel_rfl

theorem partial_throw_wrong : checked r#"var counter=0;var marker=0;var arr=[7,8,9];Object.defineProperty(arr,1,{get:function(){marker=3;throw new RangeError();}});function cb(x){counter++;return x;}assert.throws(RangeError,function(){arr.map(cb);});assert.sameValue(counter,1);assert.sameValue(marker,0);"# = some false := by kernel_rfl

theorem throw_delete_right : checked r#"var arr=[7,8,9];Object.defineProperty(arr,1,{get:function(){delete arr[2];throw new Error();}});function cb(x){return x;}assert.throws(Error,function(){arr.map(cb);});assert.sameValue(arr.hasOwnProperty(2),false);"# = some true := by kernel_rfl

theorem throw_delete_wrong : checked r#"var arr=[7,8,9];Object.defineProperty(arr,1,{get:function(){delete arr[2];throw new Error();}});function cb(x){return x;}assert.throws(Error,function(){arr.map(cb);});assert.sameValue(arr.hasOwnProperty(2),true);"# = some false := by kernel_rfl

theorem getter_before_callback_right : checked r#"var stamp=0;var arr=[];Object.defineProperty(arr,0,{get:function(){stamp=7;return 2;}});function cb(x){return x+stamp;}var out=arr.map(cb);assert.sameValue(out[0],9);"# = some true := by kernel_rfl

theorem getter_before_callback_wrong : checked r#"var stamp=0;var arr=[];Object.defineProperty(arr,0,{get:function(){stamp=7;return 2;}});function cb(x){return x+stamp;}var out=arr.map(cb);assert.sameValue(out[0],2);"# = some false := by kernel_rfl

theorem deletion_before_visit_right : checked r#"var hits=0;var arr=[1,2];Object.defineProperty(arr,0,{get:function(){delete arr[1];return 1;}});function cb(x){hits++;return x;}var out=arr.map(cb);assert.sameValue(typeof out[1],'undefined');assert.sameValue(hits,1);"# = some true := by kernel_rfl

theorem deletion_before_visit_wrong : checked r#"var hits=0;var arr=[1,2];Object.defineProperty(arr,0,{get:function(){delete arr[1];return 1;}});function cb(x){hits++;return x;}var out=arr.map(cb);assert.sameValue(typeof out[1],'undefined');assert.sameValue(hits,2);"# = some false := by kernel_rfl

theorem shrink_snapshot_right : checked r#"var hits=0;var arr=[1,2,3];Object.defineProperty(arr,0,{get:function(){arr.length=1;return 9;}});function cb(x){hits++;return x;}var out=arr.map(cb);assert.sameValue(arr.length,1);assert.sameValue(hits,1);assert.sameValue(out.length,3);"# = some true := by kernel_rfl

theorem shrink_snapshot_wrong : checked r#"var hits=0;var arr=[1,2,3];Object.defineProperty(arr,0,{get:function(){arr.length=1;return 9;}});function cb(x){hits++;return x;}var out=arr.map(cb);assert.sameValue(arr.length,1);assert.sameValue(hits,1);assert.sameValue(out.length,1);"# = some false := by kernel_rfl

theorem extension_snapshot_right : checked r#"var hits=0;var arr=[1];Object.defineProperty(arr,0,{get:function(){arr[1]=7;return 9;}});function cb(x){hits++;return x;}var out=arr.map(cb);assert.sameValue(arr.length,2);assert.sameValue(hits,1);assert.sameValue(out.length,1);"# = some true := by kernel_rfl

theorem extension_snapshot_wrong : checked r#"var hits=0;var arr=[1];Object.defineProperty(arr,0,{get:function(){arr[1]=7;return 9;}});function cb(x){hits++;return x;}var out=arr.map(cb);assert.sameValue(arr.length,2);assert.sameValue(hits,1);assert.sameValue(out.length,2);"# = some false := by kernel_rfl

theorem inherit_after_delete_right : checked r#"Array.prototype[1]=4;var arr=[1,2];Object.defineProperty(arr,0,{get:function(){delete arr[1];return 7;}});function cb(x){return x;}var out=arr.map(cb);assert.sameValue(out[1],4);"# = some true := by kernel_rfl

theorem inherit_after_delete_wrong : checked r#"Array.prototype[1]=4;var arr=[1,2];Object.defineProperty(arr,0,{get:function(){delete arr[1];return 7;}});function cb(x){return x;}var out=arr.map(cb);assert.sameValue(out[1],2);"# = some false := by kernel_rfl

theorem getter_only_prototype_right : checked r#"Object.defineProperty(Array.prototype,0,{get:function(){return 7;},configurable:true});function cb(x){return x+1;}var out=[,].map(cb);assert.sameValue(out.hasOwnProperty(0),true);assert.sameValue(out[0],8);"# = some true := by kernel_rfl

theorem getter_only_prototype_wrong : checked r#"Object.defineProperty(Array.prototype,0,{get:function(){return 7;},configurable:true});function cb(x){return x+1;}var out=[,].map(cb);assert.sameValue(out.hasOwnProperty(0),true);assert.sameValue(out[0],7);"# = some false := by kernel_rfl

theorem descending_seed_right : checked r#"var seen=0;var arr=[4,5];Object.defineProperty(arr,1,{get:function(){seen++;return 9;}});function cb(p,x){return p+x;}var out=arr.reduceRight(cb);assert.sameValue(seen,1);assert.sameValue(out,13);"# = some true := by kernel_rfl

theorem descending_seed_wrong : checked r#"var seen=0;var arr=[4,5];Object.defineProperty(arr,1,{get:function(){seen++;return 9;}});function cb(p,x){return p+x;}var out=arr.reduceRight(cb);assert.sameValue(seen,1);assert.sameValue(out,9);"# = some false := by kernel_rfl

theorem short_circuit_right : checked r#"var seen=false;var arr=[1,2];Object.defineProperty(arr,1,{get:function(){seen=true;return 9;}});function cb(x){return x===1;}assert(arr.some(cb));assert.sameValue(seen,false);"# = some true := by kernel_rfl

theorem short_circuit_wrong : checked r#"var seen=false;var arr=[1,2];Object.defineProperty(arr,1,{get:function(){seen=true;return 9;}});function cb(x){return x===1;}assert(arr.some(cb));assert.sameValue(seen,true);"# = some false := by kernel_rfl

theorem fresh_scope_right : checked r#"var current=9;var arr=[];Object.defineProperty(arr,0,{get:function(){return current;}});current=14;function cb(current){return current;}var out=arr.map(cb);assert.sameValue(out[0],14);"# = some true := by kernel_rfl

theorem fresh_scope_wrong : checked r#"var current=9;var arr=[];Object.defineProperty(arr,0,{get:function(){return current;}});current=14;function cb(current){return current;}var out=arr.map(cb);assert.sameValue(out[0],9);"# = some false := by kernel_rfl

theorem guarded_ge_right : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){return NaN;}});function cb(x){return x>=1;}assert.sameValue(arr.some(cb),false);"# = some true := by kernel_rfl

theorem guarded_ge_wrong : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){return NaN;}});function cb(x){return x>=1;}assert.sameValue(arr.some(cb),true);"# = some false := by kernel_rfl

theorem guarded_le_right : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){return NaN;}});function cb(x){return x<=1;}assert.sameValue(arr.some(cb),false);"# = some true := by kernel_rfl

theorem guarded_le_wrong : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){return NaN;}});function cb(x){return x<=1;}assert.sameValue(arr.some(cb),true);"# = some false := by kernel_rfl

theorem negative_zero_right : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){return -0;}});function cb(x){return x>=0?true:false;}assert.sameValue(arr.every(cb),true);"# = some true := by kernel_rfl

theorem negative_zero_wrong : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){return -0;}});function cb(x){return x>=0?true:false;}assert.sameValue(arr.every(cb),false);"# = some false := by kernel_rfl

theorem infinite_right : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){return Infinity;}});function cb(x){return x<=3;}assert.sameValue(arr.some(cb),false);"# = some true := by kernel_rfl

theorem infinite_wrong : checked r#"var arr=[];Object.defineProperty(arr,0,{get:function(){return Infinity;}});function cb(x){return x<=3;}assert.sameValue(arr.some(cb),true);"# = some false := by kernel_rfl

theorem compound_step_right : checked r#"var count=0;var arr=[];Object.defineProperty(arr,0,{get:function(){count+=1;return 7;}});function cb(x){count+=1;}arr.forEach(cb);assert.sameValue(count,2);"# = some true := by kernel_rfl

theorem compound_step_wrong : checked r#"var count=0;var arr=[];Object.defineProperty(arr,0,{get:function(){count+=1;return 7;}});function cb(x){count+=1;}arr.forEach(cb);assert.sameValue(count,1);"# = some false := by kernel_rfl

theorem stored_shadow_right : checked r#"var item=11;var arr=[];Object.defineProperty(arr,0,{get:function(){return item;}});function cb(x,y,z,item){return item;}var out=arr.map(cb);assert.sameValue(out[0],undefined);"# = some true := by kernel_rfl

theorem stored_shadow_wrong : checked r#"var item=11;var arr=[];Object.defineProperty(arr,0,{get:function(){return item;}});function cb(x,y,z,item){return item;}var out=arr.map(cb);assert.sameValue(out[0],11);"# = some false := by kernel_rfl

end JsProof.Test262.AccessorScripts.Controls

#print axioms JsProof.Test262.AccessorScripts.Controls.inherited_receiver_right
#print axioms JsProof.Test262.AccessorScripts.Controls.inherited_receiver_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.own_shadows_prototype_right
#print axioms JsProof.Test262.AccessorScripts.Controls.own_shadows_prototype_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.setter_only_right
#print axioms JsProof.Test262.AccessorScripts.Controls.setter_only_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.setter_length_right
#print axioms JsProof.Test262.AccessorScripts.Controls.setter_length_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.unvisited_hole_right
#print axioms JsProof.Test262.AccessorScripts.Controls.unvisited_hole_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.visited_hole_right
#print axioms JsProof.Test262.AccessorScripts.Controls.visited_hole_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.callback_validation_right
#print axioms JsProof.Test262.AccessorScripts.Controls.callback_validation_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.length_before_validation_right
#print axioms JsProof.Test262.AccessorScripts.Controls.length_before_validation_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.partial_throw_right
#print axioms JsProof.Test262.AccessorScripts.Controls.partial_throw_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.throw_delete_right
#print axioms JsProof.Test262.AccessorScripts.Controls.throw_delete_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.getter_before_callback_right
#print axioms JsProof.Test262.AccessorScripts.Controls.getter_before_callback_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.deletion_before_visit_right
#print axioms JsProof.Test262.AccessorScripts.Controls.deletion_before_visit_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.shrink_snapshot_right
#print axioms JsProof.Test262.AccessorScripts.Controls.shrink_snapshot_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.extension_snapshot_right
#print axioms JsProof.Test262.AccessorScripts.Controls.extension_snapshot_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.inherit_after_delete_right
#print axioms JsProof.Test262.AccessorScripts.Controls.inherit_after_delete_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.getter_only_prototype_right
#print axioms JsProof.Test262.AccessorScripts.Controls.getter_only_prototype_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.descending_seed_right
#print axioms JsProof.Test262.AccessorScripts.Controls.descending_seed_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.short_circuit_right
#print axioms JsProof.Test262.AccessorScripts.Controls.short_circuit_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.fresh_scope_right
#print axioms JsProof.Test262.AccessorScripts.Controls.fresh_scope_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.guarded_ge_right
#print axioms JsProof.Test262.AccessorScripts.Controls.guarded_ge_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.guarded_le_right
#print axioms JsProof.Test262.AccessorScripts.Controls.guarded_le_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.negative_zero_right
#print axioms JsProof.Test262.AccessorScripts.Controls.negative_zero_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.infinite_right
#print axioms JsProof.Test262.AccessorScripts.Controls.infinite_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.compound_step_right
#print axioms JsProof.Test262.AccessorScripts.Controls.compound_step_wrong
#print axioms JsProof.Test262.AccessorScripts.Controls.stored_shadow_right
#print axioms JsProof.Test262.AccessorScripts.Controls.stored_shadow_wrong
