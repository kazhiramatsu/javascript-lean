import Test262IteratorBuild
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorBuild
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.IteratorBuild.own_source
#print axioms JsProof.Test262.IteratorBuild.generator_self
#print axioms JsProof.Test262.IteratorBuild.yield_ready
#print axioms JsProof.Test262.IteratorBuild.yield_empty
#print axioms JsProof.Test262.IteratorBuild.configurable
#print axioms JsProof.Test262.IteratorBuild.replaced
#print axioms JsProof.Test262.IteratorBuild.constructor_arity
#print axioms JsProof.Test262.IteratorBuild.default_ctor
#print axioms JsProof.Test262.IteratorBuild.ordinary_ctor
#print axioms JsProof.Test262.IteratorBuild.checked_instance
#print axioms JsProof.Test262.IteratorBuild.checked_read
#print axioms JsProof.Test262.IteratorBuild.checked_index
#print axioms JsProof.Test262.IteratorBuild.Built.unique
#print axioms JsProof.Test262.IteratorBuild.run_iff
#print axioms JsProof.Test262.IteratorBuild.Complete.unique
#print axioms JsProof.Test262.IteratorBuild.accept_iff
#print axioms JsProof.Test262.IteratorBuild.passBoth
#print axioms JsProof.Test262.IteratorBuild.lexAll
#print axioms JsProof.Test262.IteratorBuild.parse
#print axioms JsProof.Test262.IteratorBuild.Program.both
#print axioms JsProof.Test262.IteratorBuild.Program.helpers

def accepted (source : String) (mode : Program → Bool) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any mode
  | _ => false

theorem arity_forward : accepted "var result;function MyCollection(){this.args=arguments;}result=Array.from.call(MyCollection,{length:3});assert.sameValue(result.args.length,1);assert.sameValue(result.args[0],3);assert(result instanceof MyCollection);" Program.both = true :=
  by kernel_rfl

theorem arity_custom : accepted "var thisVal,args;var callCount=2;var C=function(){thisVal=this;args=arguments;callCount+=3;};var result;var items={};items[Symbol.iterator]=function(){return {next:function(){return {done:true};}};};result=Array.from.call(C,items);assert(result instanceof C);assert.sameValue(result.constructor,C);assert.sameValue(callCount,5);assert.sameValue(thisVal,result);assert.sameValue(args.length,0);" Program.both = true :=
  by kernel_rfl

theorem gen_property : accepted "var items=function*(){yield 8;};var A=function(_length){Object.defineProperty(this,'0',{value:5,writable:false,enumerable:false,configurable:true,});};var res=Array.from.call(A,items());verifyProperty(res,'0',{value:8,writable:true,enumerable:true,configurable:true});" Program.helpers = true :=
  by kernel_rfl

theorem like_property : accepted "var items={'0':8,length:1};var A=function(_length){Object.defineProperty(this,'0',{value:5,writable:false,enumerable:false,configurable:true,});};var res=Array.from.call(A,items);verifyProperty(res,'0',{value:8,writable:true,enumerable:true,configurable:true});" Program.helpers = true :=
  by kernel_rfl

theorem empty_object : accepted "assert.sameValue(Array.from.call(Object,[]).constructor,Object);" Program.both = true :=
  by kernel_rfl

theorem null_fallback : accepted "var result=Array.from.call(null,[]);assert(result instanceof Array);assert.sameValue(result.length,0);" Program.both = true :=
  by kernel_rfl

theorem wrong_argument : accepted "var result;function MyCollection(){this.args=arguments;}result=Array.from.call(MyCollection,{length:3});assert.sameValue(result.args.length,1);assert.sameValue(result.args[0],4);assert(result instanceof MyCollection);" Program.both = false :=
  by kernel_rfl

theorem wrong_calls : accepted "var thisVal,args;var callCount=2;var C=function(){thisVal=this;args=arguments;callCount+=3;};var result;var items={};items[Symbol.iterator]=function(){return {next:function(){return {done:true};}};};result=Array.from.call(C,items);assert(result instanceof C);assert.sameValue(result.constructor,C);assert.sameValue(callCount,4);assert.sameValue(thisVal,result);assert.sameValue(args.length,0);" Program.both = false :=
  by kernel_rfl

theorem unexpected_arity : accepted "var thisVal,args;var callCount=2;var C=function(){thisVal=this;args=arguments;callCount+=3;};var result;var items={};items[Symbol.iterator]=function(){return {next:function(){return {done:true};}};};result=Array.from.call(C,items);assert(result instanceof C);assert.sameValue(result.constructor,C);assert.sameValue(callCount,5);assert.sameValue(thisVal,result);assert.sameValue(args.length,1);" Program.both = false :=
  by kernel_rfl

theorem no_yield : accepted "var items=function*(){yield\n8;};var A=function(_length){Object.defineProperty(this,'0',{value:5,writable:false,enumerable:false,configurable:true,});};var res=Array.from.call(A,items());verifyProperty(res,'0',{value:8,writable:true,enumerable:true,configurable:true});" Program.helpers = false :=
  by kernel_rfl

theorem wrong_property : accepted "var items={'0':8,length:1};var A=function(_length){Object.defineProperty(this,'0',{value:5,writable:false,enumerable:false,configurable:true,});};var res=Array.from.call(A,items);verifyProperty(res,'0',{value:7,writable:true,enumerable:true,configurable:true});" Program.helpers = false :=
  by kernel_rfl

theorem missing_helper : accepted "var items={'0':8,length:1};var A=function(_length){Object.defineProperty(this,'0',{value:5,writable:false,enumerable:false,configurable:true,});};var res=Array.from.call(A,items);verifyProperty(res,'0',{value:8,writable:true,enumerable:true,configurable:true});" Program.both = false :=
  by kernel_rfl

theorem ineligible : accepted "var items={'0':8,length:1};var A=function(_length){Object.defineProperty(this,'0',{value:5,writable:false,enumerable:false,configurable:false,});};var res=Array.from.call(A,items);verifyProperty(res,'0',{value:8,writable:true,enumerable:true,configurable:true});" Program.helpers = false :=
  by kernel_rfl
end JsProof.Test262.IteratorBuild
