import Test262ArrayOf
import Test262Reflexivity

/-!
Synthetic constructor calls and controls for error identity, ASI,
signed zero, constructor dispatch, helper selection and extra input.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayOf
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option exponentiation.threshold 4096
set_option maxHeartbeats 2400000

#print axioms JsProof.Objects.Iteration.ArrayOf.run
#print axioms JsProof.Objects.Iteration.ArrayOf.route_iff
#print axioms JsProof.Objects.Iteration.ArrayOf.write_iff
#print axioms JsProof.Objects.Iteration.ArrayOf.run_iff
#print axioms JsProof.Objects.Iteration.ArrayOf.Executes.unique
#print axioms JsProof.Objects.Iteration.ArrayOf.Defined.each
#print axioms JsProof.Objects.Iteration.ArrayOf.Writes.ends
#print axioms JsProof.Objects.Iteration.ArrayOf.Writes.normal
#print axioms JsProof.Objects.Iteration.ArrayOf.Executes.returns
#print axioms JsProof.Objects.Iteration.ArrayOf.Writes.interrupted
#print axioms JsProof.Objects.Iteration.ArrayOf.installed
#print axioms JsProof.Objects.Iteration.ArrayOf.ordinary_frame
#print axioms JsProof.Test262.ArrayOf.lexAll
#print axioms JsProof.Test262.ArrayOf.parse
#print axioms JsProof.Test262.ArrayOf.verify
#print axioms JsProof.Test262.ArrayOf.Read.no_same_line
#print axioms JsProof.Test262.ArrayOf.selected
#print axioms JsProof.Test262.ArrayOf.bound_target
#print axioms JsProof.Test262.ArrayOf.inherited_setter
#print axioms JsProof.Test262.ArrayOf.fresh_error
#print axioms JsProof.Test262.ArrayOf.recorded
#print axioms JsProof.Test262.ArrayOf.constructed_array
#print axioms JsProof.Test262.ArrayOf.allocated
#print axioms JsProof.Test262.ArrayOf.defined
#print axioms JsProof.Test262.ArrayOf.counted
#print axioms JsProof.Test262.ArrayOf.fixed_impossible
#print axioms JsProof.Test262.ArrayOf.trap_raised
#print axioms JsProof.Test262.ArrayOf.trap_effects
#print axioms JsProof.Test262.ArrayOf.checked_instance
#print axioms JsProof.Test262.ArrayOf.checked_read
#print axioms JsProof.Test262.ArrayOf.all_observed
#print axioms JsProof.Test262.ArrayOf.checked_index
#print axioms JsProof.Test262.ArrayOf.answer_iff
#print axioms JsProof.Test262.ArrayOf.Answer.caught
#print axioms JsProof.Test262.ArrayOf.trial_iff
#print axioms JsProof.Test262.ArrayOf.no_inherited_setter
#print axioms JsProof.Test262.ArrayOf.normal
#print axioms JsProof.Test262.ArrayOf.run_iff
#print axioms JsProof.Test262.ArrayOf.Ran.unique
#print axioms JsProof.Test262.ArrayOf.verify_iff
#print axioms JsProof.Test262.ArrayOf.passBoth

def sample (source : String) (helper : Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any (verify helper)
  | _ => false

theorem numeric_not_length : sample "var a=Array.of(19);assert.sameValue(a.length,1);assert.sameValue(a[0],19);" false = true := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayOf.numeric_not_length

theorem not_constructor : sample "var result=Array.of.call(Math.cos.bind(Math),4n);assert(result instanceof Array);" false = true := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayOf.not_constructor

theorem single_argument : sample "var len;var hits=0;function C(length){len=length;hits++;}Array.of.call(C,3)\nassert.sameValue(len,1);assert.sameValue(hits,1);Array.of.call(C);assert.sameValue(len,0);assert.sameValue(hits,2);" false = true := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayOf.single_argument

theorem setter_once : sample "var hits=0;var value;var _this_;function Pack(){Object.defineProperty(this,'length',{set:function(len){hits++;value=len;_this_=this;}});}var result=Array.of.call(Pack,-0);assert.sameValue(hits,1);assert.sameValue(value,1);assert.sameValue(_this_,result);" false = true := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayOf.setter_once

theorem proper_origin : sample "function T(){return new Proxy({},{defineProperty:function(){throw new Test262Error('x');}});}assert.throws(Test262Error,function(){Array.of.call(T,null,4);});" false = true := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayOf.proper_origin

theorem replaced_slot : sample "var A=function(_length){Object.defineProperty(this,'0',{value:9,writable:false,enumerable:false,configurable:true,});};var res=Array.of.call(A,7);verifyProperty(res,'0',{value:7,writable:true,enumerable:true,configurable:true,});" true = true := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayOf.replaced_slot

theorem rejected_index : sample "function T1(){Object.preventExtensions(this);}assert.throws(TypeError,function(){Array.of.call(T1,0);});function T2(){Object.defineProperty(this,0,{configurable:false,writable:true,enumerable:true});}assert.throws(TypeError,function(){Array.of.call(T2,1);})" false = true := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayOf.rejected_index

theorem minus_zero : sample "var a=Array.of(-0);assert.sameValue(a.length,1);assert.sameValue(a[0],0);" false = false := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayOf.minus_zero

theorem unparsed_suffix : sample "var a=Array.of();assert.sameValue(a.length,0);a.length=1;" false = false := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayOf.unparsed_suffix

theorem wrong_kind : sample "function T(){return new Proxy({},{defineProperty:function(){throw new Test262Error('x');}});}assert.throws(TypeError,function(){Array.of.call(T,null,4);});" false = false := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayOf.wrong_kind

theorem missing_line : sample "var len;var hits=0;function C(length){len=length;hits++;}Array.of.call(C,3)assert.sameValue(len,1);assert.sameValue(hits,1);Array.of.call(C);assert.sameValue(len,0);assert.sameValue(hits,2);" false = false := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayOf.missing_line

theorem missing_helper : sample "var A=function(_length){Object.defineProperty(this,'0',{value:9,writable:false,enumerable:false,configurable:true,});};var res=Array.of.call(A,7);verifyProperty(res,'0',{value:7,writable:true,enumerable:true,configurable:true,});" false = false := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayOf.missing_helper

theorem continued_return : sample "function T(){return\nnew Proxy({},{defineProperty:function(){throw new Test262Error('x');}});}assert.throws(Test262Error,function(){Array.of.call(T,null,4);});" false = false := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayOf.continued_return

theorem proxy_message : sample "function T() {\nreturn new Proxy({}, {defineProperty: function() {throw new Test262Error();}});\n}\nassert.throws(Test262Error,function(){\nArray.of.call(T,'z');\n},'test \"q\"');" false = true := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayOf.proxy_message

theorem paired_messages : sample "function T1() {Object.preventExtensions(this);}\nassert.throws(TypeError, function(){Array.of.call(T1,'y');},'a');\nfunction T2(){Object.defineProperty(this, 0, {configurable:false,writable:true,enumerable:true});}\nassert.throws(TypeError,function(){Array.of.call(T2,'y');},'b')" false = true := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayOf.paired_messages

theorem messages_and_arguments : sample "var hits=0;var value;var _this_;function Pack(){Object.defineProperty(this,\"length\",{set:function(len){\nhits++;\nvalue=len;\n_this_=this;}});}\nvar result = Array.of.call(Pack, 'r','t','e','s');\nassert.sameValue(hits,1,'x');assert.sameValue(\nvalue,4,\n'y'\n);assert.sameValue(_this_,result,'z');" false = true := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayOf.messages_and_arguments

theorem unterminated_message : sample "function T(){throw new Test262Error('early');}assert.throws(Test262Error,function(){Array.of.call(T);},'bad'" false = false := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayOf.unterminated_message

theorem text_required : sample "function T(){throw new Test262Error('early');}assert.throws(Test262Error,function(){Array.of.call(T);},T());" false = false := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayOf.text_required

theorem constructor_message : sample "function T(){throw new Test262Error('stop');}assert.throws(Test262Error,function(){Array.of.call(T,4n);},'constructor fails');" false = true := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayOf.constructor_message

theorem setter_message : sample "function T(){Object.defineProperty(this,'length',{set:function(){throw new Test262Error('stop');}});}assert.throws(Test262Error,function(){Array.of.call(T);},'set after zero items');" false = true := by
  kernel_rfl
#print axioms JsProof.Test262.ArrayOf.setter_message
end JsProof.Test262.ArrayOf
