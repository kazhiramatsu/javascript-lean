import Test262ArrayThis
import Test262Reflexivity

/-!
Synthetic strict and ordinary receivers, lexical shadowing,
inherited property reads and negative source controls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayThis
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

set_option maxHeartbeats 2400000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.ArrayThis.lexAll
#print axioms JsProof.Test262.ArrayThis.parse
#print axioms JsProof.Test262.ArrayThis.verify
#print axioms JsProof.Test262.ArrayThis.Read.no_continuation
#print axioms JsProof.Test262.ArrayThis.Read.no_split_return
#print axioms JsProof.Test262.ArrayThis.receiver_literal
#print axioms JsProof.Test262.ArrayThis.setup_assigned
#print axioms JsProof.Test262.ArrayThis.global_this
#print axioms JsProof.Test262.ArrayThis.distinct_storage
#print axioms JsProof.Test262.ArrayThis.inherits
#print axioms JsProof.Test262.ArrayThis.bound_iff
#print axioms JsProof.Test262.ArrayThis.event_body
#print axioms JsProof.Test262.ArrayThis.species
#print axioms JsProof.Test262.ArrayThis.explicit_binding
#print axioms JsProof.Test262.ArrayThis.no_receiver
#print axioms JsProof.Test262.ArrayThis.directive
#print axioms JsProof.Test262.ArrayThis.uses_global
#print axioms JsProof.Test262.ArrayThis.called_iff
#print axioms JsProof.Test262.ArrayThis.Called.dispatch
#print axioms JsProof.Test262.ArrayThis.checked_get
#print axioms JsProof.Test262.ArrayThis.instance_access
#print axioms JsProof.Test262.ArrayThis.accepted_iff
#print axioms JsProof.Test262.ArrayThis.Accepted.called
#print axioms JsProof.Test262.ArrayThis.run_iff
#print axioms JsProof.Test262.ArrayThis.Complete.invocation
#print axioms JsProof.Test262.ArrayThis.Complete.unique
#print axioms JsProof.Test262.ArrayThis.completed
#print axioms JsProof.Test262.ArrayThis.verify_iff
#print axioms JsProof.Test262.ArrayThis.passBoth
#print axioms JsProof.Test262.ArrayThis.passOne

def sample (s : String) (mode : Option Bool) :=
  match lexAll s with
  | .ok ts => (parse ts).any (verify mode)
  | _ => false

theorem explicit_proto : sample "var res=true;var result;function callbackfn(val,idx,obj){result=this.res;}function foo(){}foo.prototype.res=false;var f=new foo();var arr=[-0];arr.forEach(callbackfn,f)\nassert.sameValue(result,false);" none = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayThis.explicit_proto

theorem empty_test : sample "var newArr=[3n].filter(function(){});assert(Array.isArray(newArr));" none = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayThis.empty_test

theorem explicit_array : sample "var res=false;var a=new Array();a.res=true;var result;function callbackfn(val,idx,obj){result=this.res;}var arr=[16];arr.forEach(callbackfn,a);assert.sameValue(result,true);" none = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayThis.explicit_array

theorem strict_reducer : sample "var innerThisCorrect=false;function callbackfn(prevVal,curVal,idx,obj){'use strict';innerThisCorrect=this===undefined;return false;}[9].reduceRight(callbackfn,4);assert(innerThisCorrect);" (some false) = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayThis.strict_reducer

theorem strict_map : sample "var innerThisCorrect=false;function callbackfn(val,idx,obj){'use strict';innerThisCorrect=this===undefined;return false;}[23].map(callbackfn);assert(innerThisCorrect);" (some false) = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayThis.strict_map

theorem sloppy_every : sample "var global=this;function callbackfn(val,idx,obj){return this===global;}var arr=[null];assert.sameValue(arr.every(callbackfn),true);" (some false) = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayThis.sloppy_every

theorem shadow_instance : sample "function innerObj(){this._4=true;var _4=false;function callbackfn(val,idx,obj){return this._4;}var srcArr=[3];var resArr=srcArr.filter(callbackfn);this.retVal=resArr.length===0;}assert(new innerObj().retVal);" (some false) = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayThis.shadow_instance

theorem shadow_global : sample "this._81=false;(function(){var _81=true;function callbackfn(val,idx,obj){return this._81;}var srcArr=[3];var resArr=srcArr.map(callbackfn);assert.sameValue(resArr[0],false);})();" (some false) = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayThis.shadow_global

theorem shadow_call : sample "(function(){this._17=true;var _17=false;var result;function callbackfn(val,idx,obj){result=this._17;}var arr=['a'];arr.forEach(callbackfn)\nassert.sameValue(result,true);})();" (some false) = true := by kernel_rfl
#print axioms JsProof.Test262.ArrayThis.shadow_call

theorem reject_field : sample "var res=true;var result;function callbackfn(val,idx,obj){result=this.res;}function foo(){}foo.prototype.res=true;var f=new foo();var arr=[-0];arr.forEach(callbackfn,f)\nassert.sameValue(result,false);" none = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayThis.reject_field

theorem reject_line : sample "var res=true;var result;function callbackfn(val,idx,obj){result=this.res;}function foo(){}foo.prototype.res=false;var f=new foo();var arr=[-0];arr.forEach(callbackfn,f) assert.sameValue(result,false);" none = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayThis.reject_line

theorem reject_other_arg : sample "var res=true;var result;function callbackfn(val,idx,obj){result=this.res;}function foo(){}foo.prototype.res=false;var f=new foo();var arr=[-0];arr.forEach(callbackfn,foo)\nassert.sameValue(result,false);" none = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayThis.reject_other_arg

theorem escaped : sample "var innerThisCorrect=false;function callbackfn(prevVal,curVal,idx,obj){'use\\x20strict';innerThisCorrect=this===undefined;return false;}[9].reduceRight(callbackfn,4);assert(innerThisCorrect);" (some false) = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayThis.escaped

theorem strict_only : sample "var innerThisCorrect=false;function callbackfn(val,idx,obj){'use strict';innerThisCorrect=this===undefined;return false;}[23].map(callbackfn);assert(innerThisCorrect);" none = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayThis.strict_only

theorem reject_shadow : sample "function innerObj(){this._4=true;var _4=false;function callbackfn(val,idx,obj){return this._4;}var srcArr=[3];var resArr=srcArr.filter(callbackfn);this.retVal=resArr.length===1;}assert(new innerObj().retVal);" (some false) = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayThis.reject_shadow

theorem reject_global : sample "this._81=false;(function(){var _81=true;function callbackfn(val,idx,obj){return this._81;}var srcArr=[3];var resArr=srcArr.map(callbackfn);assert.sameValue(resArr[0],true);})();" (some false) = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayThis.reject_global

theorem reject_return : sample "var global=this;function callbackfn(val,idx,obj){return\nthis===global;}var arr=[null];assert.sameValue(arr.every(callbackfn),true);" (some false) = false := by kernel_rfl
#print axioms JsProof.Test262.ArrayThis.reject_return
end JsProof.Test262.ArrayThis
