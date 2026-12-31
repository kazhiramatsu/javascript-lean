import Test262FunctionApplyVectors
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.FunctionApplyVectors.Boundary

private def rejected {α : Type} (read : Runtime.Tokens → Option α) (s : String) :=
  match lexAll s with
  | .ok ts => (read ts).isNone
  | .error _ => true

theorem throw_boundary : rejected errors r#"var nonobjs=[true];for(var i=0,sz=nonobjs.length;i<sz;i++){
var f=function(){fun.apply(thisObj,nonobjs[i]);};var msg='bad';assert.throws(TypeError,f,msg);}
var args={get length(){throw
8;}};try{fun.apply(thisObj,args);}catch(e){assert.sameValue(e,8,'ok');}"# = true := by kernel_rfl

theorem map_control : rejected (method true) r#"seenThis='not seen';function strictArgsAsArray(){'use strict';seenThis=this;steps.push(NaN);return Array.prototype.map.call(arguments,function(v){return v;});}steps=[];res=strictArgsAsArray.apply(null,argsAccessors);"# = false := by kernel_rfl

theorem restricted_return : rejected (method true) r#"seenThis='not seen';function strictArgsAsArray(){'use strict';seenThis=this;steps.push(NaN);return Array.prototype.map.call(arguments,function(v){return /*
*/v;});}steps=[];res=strictArgsAsArray.apply(null,argsAccessors);"# = true := by kernel_rfl

theorem wrong_method : rejected (method true) r#"seenThis='not seen';function strictArgsAsArray(){'use strict';seenThis=this;steps.push(NaN);return Array.prototype.filter.call(arguments,function(v){return v;});}steps=[];res=strictArgsAsArray.apply(null,argsAccessors);"# = true := by kernel_rfl

theorem wrong_exception :
    rejects ⟨[],.undef,.undef,.undef,[],JsProof.Objects.FunctionSurface.num 7,JsProof.Objects.FunctionSurface.num 8⟩ = false := by
  kernel_rfl

theorem invalid_list : rejected positional "17,1);" = true := by kernel_rfl
theorem invalid_key : rejected (slot 3) "get 2(){steps.push('zero');return 3;}," = true := by kernel_rfl
theorem no_shadow : rejected (slot 3) "get 3(){var steps=[];steps.push('zero');return 3;}," = true := by kernel_rfl
theorem invalid_conversion : rejected immediate "var called=false;var argsObjectLength={length:{valueOf:function(){called=true;return 1000;}}};fun.apply({},argsObjectLength);assert.sameValue(called,true,'done');" = true := by kernel_rfl

#print axioms JsProof.Test262.FunctionApplyVectors.Boundary.throw_boundary
#print axioms JsProof.Test262.FunctionApplyVectors.Boundary.map_control
#print axioms JsProof.Test262.FunctionApplyVectors.Boundary.restricted_return
#print axioms JsProof.Test262.FunctionApplyVectors.Boundary.wrong_method
#print axioms JsProof.Test262.FunctionApplyVectors.Boundary.wrong_exception
#print axioms JsProof.Test262.FunctionApplyVectors.Boundary.invalid_list
#print axioms JsProof.Test262.FunctionApplyVectors.Boundary.invalid_key
#print axioms JsProof.Test262.FunctionApplyVectors.Boundary.no_shadow
#print axioms JsProof.Test262.FunctionApplyVectors.Boundary.invalid_conversion

end JsProof.Test262.FunctionApplyVectors.Boundary
