import Test262StringPoison
import Test262Reflexivity

/-! Unsupported or malformed constructs cannot furnish a parsed proposal. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace JsProof.Test262.StringPoison.Boundary

private def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).isSome
  | .error _ => false

theorem no_monitor : accepted "var reads=0;var tag=undefined;var r={[Symbol.match]:true,get flags(){reads+=1;return tag;}};assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(reads,1);reads=0;tag=null;assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(reads,1);assert.sameValue(hits,0);" = false := by kernel_rfl

theorem wrong_increment : accepted "var hits=0;var danger={toString(){other+=1;throw \"invoked\";},};var reads=0;var tag=undefined;var r={[Symbol.match]:true,get flags(){reads+=1;return tag;}};assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(reads,1);reads=0;tag=null;assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(reads,1);assert.sameValue(hits,0);" = false := by kernel_rfl

theorem wrong_count : accepted "var hits=0;var danger={toString(){hits+=1;throw \"invoked\";},};var reads=0;var tag=undefined;var r={[Symbol.match]:true,get flags(){hits+=1;return tag;}};assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(reads,1);reads=0;tag=null;assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(reads,1);assert.sameValue(hits,0);" = false := by kernel_rfl

theorem wrong_capture : accepted "var hits=0;var danger={toString(){hits+=1;throw \"invoked\";},};var reads=0;var tag=undefined;var r={[Symbol.match]:true,get flags(){reads+=1;return hidden;}};assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(reads,1);reads=0;tag=null;assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(reads,1);assert.sameValue(hits,0);" = false := by kernel_rfl

theorem wrong_check : accepted "var hits=0;var danger={toString(){hits+=1;throw \"invoked\";},};var reads=0;var tag=undefined;var r={[Symbol.match]:true,get flags(){reads+=1;return tag;}};assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(reads,1);reads=0;tag=null;assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(reads,1);assert.sameValue(other,0);" = false := by kernel_rfl

theorem escaped : accepted "var hits=0;var danger={toString(){hits+=1;throw \"invoked\";},};var r={[Symbol.match]:false,flags:Symbol(),[Symbol.replace](){throw new Test262Error();},toString(){throw \"invalid\";}};assert.throws(Test262Error,function(){'k'.replaceAll.call(danger,r,r);});assert.sameValue(hits,0);" = false := by kernel_rfl

theorem method : accepted "var hits=0;var danger={toString(){hits+=1;throw \"invoked\";},};var r={[Symbol.match]:false,flags:Symbol(),[Symbol.replace](){throw new Test262Error();},toString(){throw \"invalid\";}};assert.throws(Test262Error,function(){'k'.replace.call(danger,r,danger);});assert.sameValue(hits,0);" = false := by kernel_rfl

theorem wrong_subject : accepted "var hits=0;var danger={toString(){hits+=1;throw \"invoked\";},};var r={[Symbol.match]:true,flags:Symbol(),toString(){throw \"invalid\";}};assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});other.flags={toString(){throw new Test262Error();}};assert.throws(Test262Error,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(hits,0);" = false := by kernel_rfl

theorem wrong_descriptor : accepted "var hits=0;var danger={toString(){hits+=1;throw \"invoked\";},};var reads=0;var r=/t/;Object.defineProperty(r,Symbol.search,{get(){reads+=1;return 4;}});Object.defineProperty(r,\"flags\",{get(){throw new Test262Error;}});assert.throws(Test262Error,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(reads,1);assert.sameValue(hits,0);" = false := by kernel_rfl

theorem string_throw : accepted "var hits=0;var danger={toString(){hits+=1;throw \"invoked\";},};var r={get [Symbol.match](){throw 'primitive';},get flags(){throw new Test262Error();}};assert.throws(Test262Error,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(hits,0);" = false := by kernel_rfl

theorem duplicate : accepted "var hits=0;var danger={toString(){hits+=1;throw \"invoked\";},};var reads=0;var r=/t/;Object.defineProperty(r,Symbol.match,{get(){reads+=1;return 4;return 2;}});Object.defineProperty(r,\"flags\",{get(){throw new Test262Error;}});assert.throws(Test262Error,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(reads,1);assert.sameValue(hits,0);" = false := by kernel_rfl

theorem repeat_key : accepted "var hits=0;var danger={toString(){hits+=1;throw \"invoked\";},};var r={[Symbol.match]:false,flags:Symbol(),flags:'g',[Symbol.replace](){throw new Test262Error();},toString(){throw \"invalid\";}};assert.throws(Test262Error,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(hits,0);" = false := by kernel_rfl

theorem unregistered : accepted "var hits=0;var danger={toString(){hits+=1;throw \"invoked\";},};r={get [Symbol.match](){throw new Test262Error();},get flags(){throw new Test262Error();}};assert.throws(Test262Error,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(hits,0);" = false := by kernel_rfl

theorem global : accepted "var hits=0;var danger={toString(){hits+=1;throw \"invoked\";},};var String={get [Symbol.match](){throw new Test262Error();},get flags(){throw new Test262Error();}};assert.throws(Test262Error,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(hits,0);" = false := by kernel_rfl

theorem trailing : accepted "var hits=0;var danger={toString(){hits+=1;throw \"invoked\";},};var r=/A/mi;assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});Object.defineProperty(r,\"flags\",{value:\"GXG\",writable:true,configurable:true,});assert.throws(TypeError,function(){'k'.replaceAll.call(danger,r,danger);});assert.sameValue(hits,0);outside();" = false := by kernel_rfl

theorem no_call : accepted "var hits=0;var danger={toString(){hits+=1;throw \"invoked\";},};var x=/A/;assert.sameValue(hits,0);" = false := by kernel_rfl

end JsProof.Test262.StringPoison.Boundary

#print axioms JsProof.Test262.StringPoison.Boundary.no_monitor
#print axioms JsProof.Test262.StringPoison.Boundary.wrong_increment
#print axioms JsProof.Test262.StringPoison.Boundary.wrong_count
#print axioms JsProof.Test262.StringPoison.Boundary.wrong_capture
#print axioms JsProof.Test262.StringPoison.Boundary.wrong_check
#print axioms JsProof.Test262.StringPoison.Boundary.escaped
#print axioms JsProof.Test262.StringPoison.Boundary.method
#print axioms JsProof.Test262.StringPoison.Boundary.wrong_subject
#print axioms JsProof.Test262.StringPoison.Boundary.wrong_descriptor
#print axioms JsProof.Test262.StringPoison.Boundary.string_throw
#print axioms JsProof.Test262.StringPoison.Boundary.duplicate
#print axioms JsProof.Test262.StringPoison.Boundary.repeat_key
#print axioms JsProof.Test262.StringPoison.Boundary.unregistered
#print axioms JsProof.Test262.StringPoison.Boundary.global
#print axioms JsProof.Test262.StringPoison.Boundary.trailing
#print axioms JsProof.Test262.StringPoison.Boundary.no_call
