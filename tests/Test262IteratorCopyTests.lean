import Test262IteratorCopy
import Test262Reflexivity

/-!
Synthetic grammar and semantic controls. All positive and negative
checks use kernel reduction on examples independent of the upstream suite.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option Elab.async false
set_option maxHeartbeats 4800000
set_option exponentiation.threshold 4096

#print axioms JsProof.Objects.Iteration.ArrayFrom.invoke_iff
#print axioms JsProof.Objects.Iteration.ArrayFrom.perform_iff
#print axioms JsProof.Objects.Iteration.ArrayFrom.tick_iff
#print axioms JsProof.Objects.Iteration.ArrayFrom.sound
#print axioms JsProof.Objects.Iteration.ArrayFrom.Runs.complete
#print axioms JsProof.Objects.Iteration.ArrayFrom.Runs.unique
#print axioms JsProof.Objects.Iteration.ArrayFrom.invalid_mapper
#print axioms JsProof.Objects.Iteration.ArrayFrom.construct_first
#print axioms JsProof.Objects.Iteration.ArrayFrom.iter_args
#print axioms JsProof.Objects.Iteration.ArrayFrom.array_like_args
#print axioms JsProof.Objects.Iteration.ArrayFrom.failed_advance
#print axioms JsProof.Objects.Iteration.ArrayFrom.after_done
#print axioms JsProof.Objects.Iteration.ArrayFrom.mapper_args
#print axioms JsProof.Objects.Iteration.ArrayFrom.priority
#print axioms JsProof.Objects.Iteration.ArrayFrom.closed
#print axioms JsProof.Objects.Iteration.ArrayFrom.map_error
#print axioms JsProof.Objects.Iteration.ArrayFrom.define_error

#print axioms JsProof.Objects.Iteration.ArrayFrom.define_array_like

#print axioms JsProof.Objects.Iteration.ArrayFrom.limit
#print axioms JsProof.Objects.Iteration.ArrayFrom.final_set
#print axioms JsProof.Objects.Iteration.ArrayFrom.measured
#print axioms JsProof.Objects.Iteration.ArrayFrom.unavailable
#print axioms JsProof.Objects.Iteration.ArrayFrom.installed
#print axioms JsProof.Objects.Iteration.ArrayFrom.strict_length
#print axioms JsProof.Objects.Iteration.ArrayFrom.array_built
#print axioms JsProof.Test262.IteratorCopy.origins
#print axioms JsProof.Test262.IteratorCopy.closed
#print axioms JsProof.Test262.IteratorCopy.locked_initial
#print axioms JsProof.Test262.IteratorCopy.locked_rejects
#print axioms JsProof.Test262.IteratorCopy.sealed_rejects
#print axioms JsProof.Test262.IteratorCopy.through_setter
#print axioms JsProof.Test262.IteratorCopy.return_kept
#print axioms JsProof.Test262.IteratorCopy.observed_iff
#print axioms JsProof.Test262.IteratorCopy.correct
#print axioms JsProof.Test262.IteratorCopy.Verified.unique
#print axioms JsProof.Test262.IteratorCopy.Verified.type_error
#print axioms JsProof.Test262.IteratorCopy.Verified.test_error
#print axioms JsProof.Test262.IteratorCopy.check_iff
#print axioms JsProof.Test262.IteratorCopy.passBoth
#print axioms JsProof.Test262.IteratorCopy.lexAll
#print axioms JsProof.Test262.IteratorCopy.parse
#print axioms JsProof.Test262.IteratorCopy.Program.both

def accepted (source : String) : Bool :=
  match lexAll source with
  | .ok ts => (parse ts).any Program.both
  | _ => false

open Iteration

def observedPhase (source : String) : Option ArrayFrom.Phase := do
  let .ok ts := lexAll source | none
  let p ← parse ts
  let a ← p.attempts.head?
  return (← a.run).phase

def synthetic_nonfunction := "assert.throws(TypeError,function(){Array.from([],false);},'synthetic');assert.throws(TypeError,function(){Array.from([],Symbol('test'));},'synthetic');assert.throws(TypeError,function(){Array.from([],{});},'synthetic');"

theorem stage_nonfunction : observedPhase synthetic_nonfunction = some .mapperCheck := by kernel_rfl

def synthetic_nullish := "assert.throws(TypeError,function(){Array.from(undefined);},'synthetic');"

theorem stage_nullish : observedPhase synthetic_nullish = some .getMethod := by kernel_rfl

def synthetic_methodGetter := "var items={};Object.defineProperty(items,Symbol.iterator,{get:function(){throw new Test262Error();}});assert.throws(Test262Error,function(){Array.from(items);},'synthetic');"

theorem stage_methodGetter : observedPhase synthetic_methodGetter = some .getMethod := by kernel_rfl

def synthetic_opener := "var items={};items[Symbol.iterator]=function(){throw new Test262Error();};assert.throws(Test262Error,function(){Array.from(items);},'synthetic');"

theorem stage_opener : observedPhase synthetic_opener = some .openIterator := by kernel_rfl

def synthetic_construction := "var C=function(){throw new Test262Error();};var items={};items[Symbol.iterator]=function(){return {next:function(){return {done:true};}};};assert.throws(Test262Error,function(){Array.from.call(C,items);},'synthetic');"

theorem stage_construction : observedPhase synthetic_construction = some .construct := by kernel_rfl

def synthetic_advanceError := "var closeCount=5;var items={};items[Symbol.iterator]=function(){return {return:function(){closeCount+=1;},next:function(){throw new Test262Error();}};};assert.throws(Test262Error,function(){Array.from(items);},'synthetic');assert.sameValue(closeCount,5);"

theorem stage_advanceError : observedPhase synthetic_advanceError = some (.pull .advance) := by kernel_rfl

def synthetic_poisoned := "var items={};var poisonedValue={};Object.defineProperty(poisonedValue,'value',{get:function(){throw new Test262Error();}});items[Symbol.iterator]=function(){return {next:function(){return poisonedValue;}};};assert.throws(Test262Error,function(){Array.from(items);},'synthetic');"

theorem stage_poisoned : observedPhase synthetic_poisoned = some (.pull .value) := by kernel_rfl

def synthetic_mapClose := "var closeCount=5;var mapFn=function(){throw new Test262Error();};var items={};items[Symbol.iterator]=function(){return {return:function(){closeCount+=1;},next:function(){return {done:false};}};};assert.throws(Test262Error,function(){Array.from(items,mapFn);},'synthetic');assert.sameValue(closeCount,6);"

theorem stage_mapClose : observedPhase synthetic_mapClose = some .map := by kernel_rfl

def synthetic_defineClose := "var C=function(){Object.defineProperty(this,'0',{writable:true,configurable:false});};var closeCount=5;var items={};var nextResult={done:false};items[Symbol.iterator]=function(){return {return:function(){closeCount+=1;},next:function(){var result=nextResult;nextResult={done:true};return result;}};};assert.throws(TypeError,function(){Array.from.call(C,items);},'synthetic');assert.sameValue(closeCount,6);"

theorem stage_defineClose : observedPhase synthetic_defineClose = some .define := by kernel_rfl

def synthetic_setterFail := "var poisonedPrototypeLength=function(){};var items={};Object.defineProperty(poisonedPrototypeLength.prototype,'length',{set:function(_){throw new Test262Error();}});items[Symbol.iterator]=function(){return {next:function(){return {done:true};}};};assert.throws(Test262Error,function(){Array.from.call(poisonedPrototypeLength,items);},'synthetic');"

theorem stage_setterFail : observedPhase synthetic_setterFail = some .finish := by kernel_rfl

def synthetic_plainFail := "var items={length:2};var A1=function(_length){Object.defineProperty(this,'0',{writable:true,configurable:false});};assert.throws(TypeError,function(){Array.from.call(A1,items);},'synthetic');var A2=function(_length){this.length=0;Object.preventExtensions(this);};assert.throws(TypeError,function(){Array.from.call(A2,items);},'synthetic');"

theorem stage_plainFail : observedPhase synthetic_plainFail = some .define := by kernel_rfl

theorem nonfunction : accepted synthetic_nonfunction = true :=
  by kernel_rfl

theorem nullish : accepted synthetic_nullish = true :=
  by kernel_rfl

theorem methodGetter : accepted synthetic_methodGetter = true :=
  by kernel_rfl

theorem opener : accepted synthetic_opener = true :=
  by kernel_rfl

theorem construction : accepted synthetic_construction = true :=
  by kernel_rfl

theorem advanceError : accepted synthetic_advanceError = true :=
  by kernel_rfl

theorem poisoned : accepted synthetic_poisoned = true :=
  by kernel_rfl

theorem mapClose : accepted synthetic_mapClose = true :=
  by kernel_rfl

theorem defineClose : accepted synthetic_defineClose = true :=
  by kernel_rfl

theorem setterFail : accepted synthetic_setterFail = true :=
  by kernel_rfl

theorem plainFail : accepted synthetic_plainFail = true :=
  by kernel_rfl

theorem undefinedMapper : accepted "assert.throws(TypeError,function(){Array.from([],undefined);},'synthetic');" = false :=
  by kernel_rfl

theorem uncaught : accepted "var closeCount=5;var mapFn=function(){throw new Test262Error();};var items={};items[Symbol.iterator]=function(){return {return:function(){closeCount+=1;},next:function(){return {done:false};}};};assert.throws(Test262Error,function(){Array.from(items,mapFn);},'synthetic');assert.sameValue(closeCount,5);" = false :=
  by kernel_rfl

theorem failureClass : accepted "var C=function(){Object.defineProperty(this,'0',{writable:true,configurable:false});};var closeCount=5;var items={};var nextResult={done:false};items[Symbol.iterator]=function(){return {return:function(){closeCount+=1;},next:function(){var result=nextResult;nextResult={done:true};return result;}};};assert.throws(Test262Error,function(){Array.from.call(C,items);},'synthetic');assert.sameValue(closeCount,6);" = false :=
  by kernel_rfl

theorem doesNotThrow : accepted "var poisonedPrototypeLength=function(){};var items={};Object.defineProperty(poisonedPrototypeLength.prototype,'length',{set:function(_){throw new Test262Error();}});items[Symbol.iterator]=function(){return {next:function(){return {done:false};}};};assert.throws(Test262Error,function(){Array.from.call(poisonedPrototypeLength,items);},'synthetic');" = false :=
  by kernel_rfl

theorem infinite : accepted "var items={};items[Symbol.iterator]=function(){return {next:function(){return {done:false};}};};assert.throws(Test262Error,function(){Array.from(items);},'synthetic');" = false :=
  by kernel_rfl

theorem malformed : accepted "var closeCount=5;var mapFn=function(){throw\nnew Test262Error();};var items={};items[Symbol.iterator]=function(){return {return:function(){closeCount+=1;},next:function(){return {done:false};}};};assert.throws(Test262Error,function(){Array.from(items,mapFn);},'synthetic');assert.sameValue(closeCount,6);" = false :=
  by kernel_rfl
end JsProof.Test262.IteratorCopy
