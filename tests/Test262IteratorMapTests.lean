import Test262IteratorMap
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorMap
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096


#print axioms JsProof.Test262.IteratorMap.origin
#print axioms JsProof.Test262.IteratorMap.shifted
#print axioms JsProof.Test262.IteratorMap.new_iterator
#print axioms JsProof.Test262.IteratorMap.bound
#print axioms JsProof.Test262.IteratorMap.unbound
#print axioms JsProof.Test262.IteratorMap.explicit_receiver
#print axioms JsProof.Test262.IteratorMap.two_arguments
#print axioms JsProof.Test262.IteratorMap.pushed
#print axioms JsProof.Test262.IteratorMap.numeric_result
#print axioms JsProof.Test262.IteratorMap.projection
#print axioms JsProof.Test262.IteratorMap.View.resolved
#print axioms JsProof.Test262.IteratorMap.View.all_iff
#print axioms JsProof.Test262.IteratorMap.verify_iff
#print axioms JsProof.Test262.IteratorMap.Completed.unique
#print axioms JsProof.Test262.IteratorMap.Completed.agrees
#print axioms JsProof.Test262.IteratorMap.run_iff
#print axioms JsProof.Test262.IteratorMap.check_iff
#print axioms JsProof.Test262.IteratorMap.both_iff
#print axioms JsProof.Test262.IteratorMap.Passed.unique
#print axioms JsProof.Test262.IteratorMap.pass
#print axioms JsProof.Test262.IteratorMap.passBoth
#print axioms JsProof.Test262.IteratorMap.lexAll
#print axioms JsProof.Test262.IteratorMap.parse
#print axioms JsProof.Test262.IteratorMap.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

theorem arguments_regardless_of_arity : accepted "var list={'0':-1,'1':3,'2':4,length:3};var calls=[];var thisArg={};function mapFn(value){calls.push({args:arguments,thisArg:this});return value*3;}var result=Array.from(list,mapFn,thisArg);assert.sameValue(result[0],-3);assert.sameValue(calls[1].args[1],1);assert.sameValue(calls[2].thisArg,thisArg);" = true :=
  by kernel_rfl

theorem observed_arguments : accepted "var args=[];var firstResult={done:false,value:{}};var secondResult={done:false,value:{}};var mapFn=function(value,idx){args.push(arguments);};var items={};var nextResult=firstResult;var nextNextResult=secondResult;items[Symbol.iterator]=function(){return {next:function(){var result=nextResult;nextResult=nextNextResult;nextNextResult={done:true};return result;}};};Array.from(items,mapFn);assert.sameValue(args[1].length,2);assert.sameValue(args[0][0],firstResult.value);assert.sameValue(args[0][2],undefined);" = true :=
  by kernel_rfl

theorem returned_identity : accepted "var thisVals=[];var nextResult={done:false,value:{}};var nextNextResult={done:false,value:{}};var firstReturnVal={};var secondReturnVal={};var mapFn=function(value,idx){var returnVal=nextReturnVal;nextReturnVal=nextNextReturnVal;nextNextReturnVal=null;return returnVal;};var nextReturnVal=firstReturnVal;var nextNextReturnVal=secondReturnVal;var items={};var result;items[Symbol.iterator]=function(){return {next:function(){var result=nextResult;nextResult=nextNextResult;nextNextResult={done:true};return result;}};};result=Array.from(items,mapFn);assert.sameValue(result[1],secondReturnVal);assert.sameValue(thisVals.length,0);" = true :=
  by kernel_rfl

theorem target_is_dense : accepted "var items={};var firstIterResult={done:false,value:{}};var secondIterResult={done:false,value:{}};var thirdIterResult={done:true,value:{}};var nextIterResult=firstIterResult;var nextNextIterResult=secondIterResult;var result;items[Symbol.iterator]=function(){return {next:function(){var result=nextIterResult;nextIterResult=nextNextIterResult;nextNextIterResult=thirdIterResult;return result;}};};result=Array.from(items);assert.sameValue(result.length,2);assert.sameValue(result[2],undefined);" = true :=
  by kernel_rfl

theorem reopened : accepted "var items={};var result,nextIterResult,lastIterResult;items[Symbol.iterator]=function(){return {next:function(){var result=nextIterResult;nextIterResult=lastIterResult;return result;}};};nextIterResult=lastIterResult={done:true};result=Array.from(items);assert.sameValue(result.length,0);nextIterResult={done:false};lastIterResult={done:true};result=Array.from(items);assert.sameValue(result[0],undefined);assert.sameValue(result.length,1);" = true :=
  by kernel_rfl

theorem wrong_ordinal : accepted "var args=[];var firstResult={done:false,value:{}};var secondResult={done:false,value:{}};var mapFn=function(value,idx){args.push(arguments);};var items={};var nextResult=firstResult;var nextNextResult=secondResult;items[Symbol.iterator]=function(){return {next:function(){var result=nextResult;nextResult=nextNextResult;nextNextResult={done:true};return result;}};};Array.from(items,mapFn);assert.sameValue(args[1][1],0);" = false :=
  by kernel_rfl

theorem stale_target : accepted "var items={};var result,nextIterResult,lastIterResult;items[Symbol.iterator]=function(){return {next:function(){var result=nextIterResult;nextIterResult=lastIterResult;return result;}};};nextIterResult=lastIterResult={done:true};result=Array.from(items);assert.sameValue(result.length,0);nextIterResult={done:false};lastIterResult={done:true};result=Array.from(items);assert.sameValue(result.length,0);" = false :=
  by kernel_rfl

theorem wrong_reference : accepted "var items={};var firstIterResult={done:false,value:{}};var secondIterResult={done:false,value:{}};var thirdIterResult={done:true,value:{}};var nextIterResult=firstIterResult;var nextNextIterResult=secondIterResult;var result;items[Symbol.iterator]=function(){return {next:function(){var result=nextIterResult;nextIterResult=nextNextIterResult;nextNextIterResult=thirdIterResult;return result;}};};result=Array.from(items);assert.sameValue(result[0],secondIterResult.value);" = false :=
  by kernel_rfl

theorem absent_alias : accepted "var thisVals=[];var nextResult={done:false,value:{}};var nextNextResult={done:false,value:{}};var mapFn=function(){thisVals.push(this);};var items={};items[Symbol.iterator]=function(){return {next:function(){var result=nextResult;nextResult=nextNextResult;nextNextResult={done:true};return result;}};};Array.from(items,mapFn);assert.sameValue(thisVal,thisVal);" = false :=
  by kernel_rfl

theorem global_out_of_scope : accepted "var list={'0':-1,'1':3,'2':4,length:3};var calls=[];function mapFn(value){calls.push({args:arguments,thisArg:this});return value*3;}var result=Array.from(list,mapFn);assert.sameValue(this.length,undefined);" = false :=
  by kernel_rfl

theorem newline_after_return : accepted "var list={'0':-1,'1':3,'2':4,length:3};var calls=[];function mapFn(value){calls.push({args:arguments,thisArg:this});return\nvalue*3;}var result=Array.from(list,mapFn);assert.sameValue(result[0],-3);" = false :=
  by kernel_rfl
def acceptedInMode (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem ordinaryThis :
    let src := "var list={'0':-1,'1':3,'2':4,length:3};var calls=[];function mapFn(value){calls.push({args:arguments,thisArg:this});return value*3;}var result=Array.from(list,mapFn);assert.sameValue(calls[1].thisArg,this);"
    acceptedInMode src (fun p => p.check false) = true ∧
    acceptedInMode src (fun p => p.check true) = false := by
  constructor <;> kernel_rfl

theorem strictThis :
    let src := "var thisVals=[];var nextResult={done:false,value:{}};var nextNextResult={done:false,value:{}};var mapFn=function(){thisVals.push(this);};var items={};items[Symbol.iterator]=function(){return {next:function(){var result=nextResult;nextResult=nextNextResult;nextNextResult={done:true};return result;}};};Array.from(items,mapFn);assert.sameValue(thisVals[0],undefined);"
    acceptedInMode src (fun p => p.check true) = true ∧
    acceptedInMode src (fun p => p.check false) = false := by
  constructor <;> kernel_rfl

theorem plainIife :
    let src := "var thisVals=[];var nextResult={done:false,value:{}};var nextNextResult={done:false,value:{}};var mapFn=function(){thisVals.push(this);};var items={};var global=function(){return this;}();items[Symbol.iterator]=function(){return {next:function(){var result=nextResult;nextResult=nextNextResult;nextNextResult={done:true};return result;}};};Array.from(items,mapFn);assert.sameValue(thisVals[1],global);assert.sameValue(global,this);"
    acceptedInMode src (fun p => p.check false) = true ∧
    acceptedInMode src (fun p => p.check true) = false := by
  constructor <;> kernel_rfl
end JsProof.Test262.IteratorMap
