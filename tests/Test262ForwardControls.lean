import Test262Forward
import Test262Reflexivity

/-! Independent programs including deliberately wrong postconditions.
The paired Node runner reads these same sources and expected verdicts. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.ForwardScripts.Controls

private def checked (source : String) : Option Bool :=
  match lexAll source with
  | .ok ts => match parse ts with
    | some ss => some (check ss)
    | none => none
  | .error _ => none

theorem absent_shadows_right : checked r#"var missing=4;var route=function(item,missing){return Array.prototype.indexOf.call(arguments,missing);};assert.sameValue(route(4),-1);"# = some true := by kernel_rfl

theorem absent_shadows_wrong : checked r#"var missing=4;var route=function(item,missing){return Array.prototype.indexOf.call(arguments,missing);};assert.sameValue(route(4),0);"# = some false := by kernel_rfl

theorem present_shadows_right : checked r#"var origin=2;var locate=function(origin){return Array.prototype.lastIndexOf.call(arguments,origin);};assert.sameValue(locate(8,2),0);assert.sameValue(origin,2);"# = some true := by kernel_rfl

theorem present_shadows_wrong : checked r#"var origin=2;var locate=function(origin){return Array.prototype.lastIndexOf.call(arguments,origin);};assert.sameValue(locate(8,2),1);assert.sameValue(origin,2);"# = some false := by kernel_rfl

theorem retained_outer_right : checked r#"var reading=14;function callbackfn(){return reading;}var route=function(reading){return Array.prototype.map.call(arguments,callbackfn);};var result=route(8);assert.sameValue(result[0],14);"# = some true := by kernel_rfl

theorem retained_outer_wrong : checked r#"var reading=14;function callbackfn(){return reading;}var route=function(reading){return Array.prototype.map.call(arguments,callbackfn);};var result=route(8);assert.sameValue(result[0],8);"# = some false := by kernel_rfl

theorem missing_callback_formal_right : checked r#"var peek=7;function callbackfn(payload,position,collection,peek){return peek;}var route=function(){return Array.prototype.map.call(arguments,callbackfn);};var result=route(8);assert.sameValue(result[0],undefined);"# = some true := by kernel_rfl

theorem missing_callback_formal_wrong : checked r#"var peek=7;function callbackfn(payload,position,collection,peek){return peek;}var route=function(){return Array.prototype.map.call(arguments,callbackfn);};var result=route(8);assert.sameValue(result[0],7);"# = some false := by kernel_rfl

theorem callback_formal_right : checked r#"var marker=11;function callbackfn(marker){return marker;}var forwardCall=function(){return Array.prototype.map.call(arguments,callbackfn);};var sampled=forwardCall(8);assert.sameValue(sampled[0],8);assert.sameValue(marker,11);"# = some true := by kernel_rfl

theorem callback_formal_wrong : checked r#"var marker=11;function callbackfn(marker){return marker;}var forwardCall=function(){return Array.prototype.map.call(arguments,callbackfn);};var sampled=forwardCall(8);assert.sameValue(sampled[0],11);assert.sameValue(marker,11);"# = some false := by kernel_rfl

theorem escaped_identity_right : checked r#"var captured;function callbackfn(x,y,items){return captured===items;}var retain=function(){captured=arguments;return Array.prototype.every.call(arguments,callbackfn);};assert.sameValue(retain(3,5),true);assert.sameValue(captured.length,2);"# = some true := by kernel_rfl

theorem escaped_identity_wrong : checked r#"var captured;function callbackfn(x,y,items){return captured===items;}var retain=function(){captured=arguments;return Array.prototype.every.call(arguments,callbackfn);};assert.sameValue(retain(3,5),false);assert.sameValue(captured.length,2);"# = some false := by kernel_rfl

theorem fresh_callback_arguments_right : checked r#"var captured;function cb(){return arguments===captured;}var retain=function(){captured=arguments;return Array.prototype.some.call(arguments,cb);};assert.sameValue(retain(3),false);"# = some true := by kernel_rfl

theorem fresh_callback_arguments_wrong : checked r#"var captured;function cb(){return arguments===captured;}var retain=function(){captured=arguments;return Array.prototype.some.call(arguments,cb);};assert.sameValue(retain(3),true);"# = some false := by kernel_rfl

theorem escaped_payload_right : checked r#"var snapshot;var retain=function(first){arguments[0]=12;snapshot=arguments;return Array.prototype.indexOf.call(arguments,12);};assert.sameValue(retain(3),0);assert.sameValue(snapshot[0],12);"# = some true := by kernel_rfl

theorem escaped_payload_wrong : checked r#"var snapshot;var retain=function(first){arguments[0]=12;snapshot=arguments;return Array.prototype.indexOf.call(arguments,12);};assert.sameValue(retain(3),0);assert.sameValue(snapshot[0],3);"# = some false := by kernel_rfl

theorem missing_entry_right : checked r#"var retain=function(first){delete arguments[0];return Array.prototype.indexOf.call(arguments,undefined);};assert.sameValue(retain(3),-1);"# = some true := by kernel_rfl

theorem missing_entry_wrong : checked r#"var retain=function(first){delete arguments[0];return Array.prototype.indexOf.call(arguments,undefined);};assert.sameValue(retain(3),0);"# = some false := by kernel_rfl

theorem included_hole_right : checked r#"var retain=function(first){delete arguments[0];return Array.prototype.includes.call(arguments,undefined);};assert.sameValue(retain(3),true);"# = some true := by kernel_rfl

theorem included_hole_wrong : checked r#"var retain=function(first){delete arguments[0];return Array.prototype.includes.call(arguments,undefined);};assert.sameValue(retain(3),false);"# = some false := by kernel_rfl

theorem unmapped_after_delete_right : checked r#"var keep=function(first){delete arguments[0];arguments[0]=17;first=12;return Array.prototype.indexOf.call(arguments,17);};assert.sameValue(keep(3),0);"# = some true := by kernel_rfl

theorem unmapped_after_delete_wrong : checked r#"var keep=function(first){delete arguments[0];arguments[0]=17;first=12;return Array.prototype.indexOf.call(arguments,17);};assert.sameValue(keep(3),-1);"# = some false := by kernel_rfl

theorem missing_argument_write_right : checked r#"var keep=function(item){arguments[0]=17;assert.sameValue(item,undefined);return Array.prototype.indexOf.call(arguments,17);};assert.sameValue(keep(),-1);"# = some true := by kernel_rfl

theorem missing_argument_write_wrong : checked r#"var keep=function(item){arguments[0]=17;assert.sameValue(item,undefined);return Array.prototype.indexOf.call(arguments,17);};assert.sameValue(keep(),0);"# = some false := by kernel_rfl

theorem edit_before_reduction_right : checked r#"function callbackfn(total,current){return total+current;}var fold=function(){arguments[0]=7;delete arguments[2];return Array.prototype.reduce.call(arguments,callbackfn,10);};assert.sameValue(fold(1,2,3),19);"# = some true := by kernel_rfl

theorem edit_before_reduction_wrong : checked r#"function callbackfn(total,current){return total+current;}var fold=function(){arguments[0]=7;delete arguments[2];return Array.prototype.reduce.call(arguments,callbackfn,10);};assert.sameValue(fold(1,2,3),16);"# = some false := by kernel_rfl

theorem short_circuit_right : checked r#"var hits=0;function callbackfn1(){return false;}function callbackfn2(){hits++;return true;}var route=function(){return Array.prototype.some.call(arguments,callbackfn1)&&Array.prototype.some.call(arguments,callbackfn2);};assert.sameValue(route(1),false);assert.sameValue(hits,0);"# = some true := by kernel_rfl

theorem short_circuit_wrong : checked r#"var hits=0;function callbackfn1(){return false;}function callbackfn2(){hits++;return true;}var route=function(){return Array.prototype.some.call(arguments,callbackfn1)&&Array.prototype.some.call(arguments,callbackfn2);};assert.sameValue(route(1),false);assert.sameValue(hits,1);"# = some false := by kernel_rfl

theorem next_call_state_right : checked r#"var hits=0;function callbackfn1(){hits++;return true;}var route=function(){return Array.prototype.some.call(arguments,callbackfn1)&&Array.prototype.some.call(arguments,callbackfn1);};assert(route(1));assert.sameValue(hits,2);"# = some true := by kernel_rfl

theorem next_call_state_wrong : checked r#"var hits=0;function callbackfn1(){hits++;return true;}var route=function(){return Array.prototype.some.call(arguments,callbackfn1)&&Array.prototype.some.call(arguments,callbackfn1);};assert(route(1));assert.sameValue(hits,1);"# = some false := by kernel_rfl

theorem read_outer_after_call_right : checked r#"var visits=0;function cb(){visits++;}var route=function(){Array.prototype.forEach.call(arguments,cb);return visits;};assert.sameValue(route(1,2),2);"# = some true := by kernel_rfl

theorem read_outer_after_call_wrong : checked r#"var visits=0;function cb(){visits++;}var route=function(){Array.prototype.forEach.call(arguments,cb);return visits;};assert.sameValue(route(1,2),0);"# = some false := by kernel_rfl

theorem hoisted_callback_right : checked r#"var route=function(){return Array.prototype.filter.call(arguments,predicate);};var result=route(3,4);function predicate(value){return value===3;}assert.sameValue(result.length,1);"# = some true := by kernel_rfl

theorem hoisted_callback_wrong : checked r#"var route=function(){return Array.prototype.filter.call(arguments,predicate);};var result=route(3,4);function predicate(value){return value===3;}assert.sameValue(result.length,2);"# = some false := by kernel_rfl

theorem parameter_this_right : checked r#"function cb(value){return this.valueOf()===value;}var route=function(selected){return Array.prototype.every.call(arguments,cb,selected);};assert.sameValue(route(3,3),true);"# = some true := by kernel_rfl

theorem parameter_this_wrong : checked r#"function cb(value){return this.valueOf()===value;}var route=function(selected){return Array.prototype.every.call(arguments,cb,selected);};assert.sameValue(route(3,3),false);"# = some false := by kernel_rfl

theorem local_name_right : checked r#"var temp=9;function cb(){return false;}var route=function(){var temp=Array.prototype.filter.call(arguments,cb);return temp.length===0;};assert(route(3));assert.sameValue(temp,9);"# = some true := by kernel_rfl

theorem local_name_wrong : checked r#"var temp=9;function cb(){return false;}var route=function(){var temp=Array.prototype.filter.call(arguments,cb);return temp.length===0;};assert(route(3));assert.sameValue(temp,0);"# = some false := by kernel_rfl

theorem separate_frames_right : checked r#"function callbackfn(item){return arguments;}var wrap=function(){return Array.prototype.map.call(arguments,callbackfn);};var out=wrap(7,8);assert.notSameValue(out[0],out[1]);"# = some true := by kernel_rfl

theorem separate_frames_wrong : checked r#"function callbackfn(item){return arguments;}var wrap=function(){return Array.prototype.map.call(arguments,callbackfn);};var out=wrap(7,8);assert.sameValue(out[0],out[1]);"# = some false := by kernel_rfl

theorem search_nan_right : checked r#"var route=function(){return Array.prototype.indexOf.call(arguments,NaN);};assert.sameValue(route(NaN),-1);"# = some true := by kernel_rfl

theorem search_nan_wrong : checked r#"var route=function(){return Array.prototype.indexOf.call(arguments,NaN);};assert.sameValue(route(NaN),0);"# = some false := by kernel_rfl

theorem includes_nan_right : checked r#"var route=function(){return Array.prototype.includes.call(arguments,NaN);};assert.sameValue(route(NaN),true);"# = some true := by kernel_rfl

theorem includes_nan_wrong : checked r#"var route=function(){return Array.prototype.includes.call(arguments,NaN);};assert.sameValue(route(NaN),false);"# = some false := by kernel_rfl

end JsProof.Test262.ForwardScripts.Controls

#print axioms JsProof.Test262.ForwardScripts.Controls.absent_shadows_right
#print axioms JsProof.Test262.ForwardScripts.Controls.absent_shadows_wrong
#print axioms JsProof.Test262.ForwardScripts.Controls.present_shadows_right
#print axioms JsProof.Test262.ForwardScripts.Controls.present_shadows_wrong
#print axioms JsProof.Test262.ForwardScripts.Controls.retained_outer_right
#print axioms JsProof.Test262.ForwardScripts.Controls.retained_outer_wrong
#print axioms JsProof.Test262.ForwardScripts.Controls.missing_callback_formal_right
#print axioms JsProof.Test262.ForwardScripts.Controls.missing_callback_formal_wrong
#print axioms JsProof.Test262.ForwardScripts.Controls.callback_formal_right
#print axioms JsProof.Test262.ForwardScripts.Controls.callback_formal_wrong
#print axioms JsProof.Test262.ForwardScripts.Controls.escaped_identity_right
#print axioms JsProof.Test262.ForwardScripts.Controls.escaped_identity_wrong
#print axioms JsProof.Test262.ForwardScripts.Controls.fresh_callback_arguments_right
#print axioms JsProof.Test262.ForwardScripts.Controls.fresh_callback_arguments_wrong
#print axioms JsProof.Test262.ForwardScripts.Controls.escaped_payload_right
#print axioms JsProof.Test262.ForwardScripts.Controls.escaped_payload_wrong
#print axioms JsProof.Test262.ForwardScripts.Controls.missing_entry_right
#print axioms JsProof.Test262.ForwardScripts.Controls.missing_entry_wrong
#print axioms JsProof.Test262.ForwardScripts.Controls.included_hole_right
#print axioms JsProof.Test262.ForwardScripts.Controls.included_hole_wrong
#print axioms JsProof.Test262.ForwardScripts.Controls.unmapped_after_delete_right
#print axioms JsProof.Test262.ForwardScripts.Controls.unmapped_after_delete_wrong
#print axioms JsProof.Test262.ForwardScripts.Controls.missing_argument_write_right
#print axioms JsProof.Test262.ForwardScripts.Controls.missing_argument_write_wrong
#print axioms JsProof.Test262.ForwardScripts.Controls.edit_before_reduction_right
#print axioms JsProof.Test262.ForwardScripts.Controls.edit_before_reduction_wrong
#print axioms JsProof.Test262.ForwardScripts.Controls.short_circuit_right
#print axioms JsProof.Test262.ForwardScripts.Controls.short_circuit_wrong
#print axioms JsProof.Test262.ForwardScripts.Controls.next_call_state_right
#print axioms JsProof.Test262.ForwardScripts.Controls.next_call_state_wrong
#print axioms JsProof.Test262.ForwardScripts.Controls.read_outer_after_call_right
#print axioms JsProof.Test262.ForwardScripts.Controls.read_outer_after_call_wrong
#print axioms JsProof.Test262.ForwardScripts.Controls.hoisted_callback_right
#print axioms JsProof.Test262.ForwardScripts.Controls.hoisted_callback_wrong
#print axioms JsProof.Test262.ForwardScripts.Controls.parameter_this_right
#print axioms JsProof.Test262.ForwardScripts.Controls.parameter_this_wrong
#print axioms JsProof.Test262.ForwardScripts.Controls.local_name_right
#print axioms JsProof.Test262.ForwardScripts.Controls.local_name_wrong
#print axioms JsProof.Test262.ForwardScripts.Controls.separate_frames_right
#print axioms JsProof.Test262.ForwardScripts.Controls.separate_frames_wrong
#print axioms JsProof.Test262.ForwardScripts.Controls.search_nan_right
#print axioms JsProof.Test262.ForwardScripts.Controls.search_nan_wrong
#print axioms JsProof.Test262.ForwardScripts.Controls.includes_nan_right
#print axioms JsProof.Test262.ForwardScripts.Controls.includes_nan_wrong
