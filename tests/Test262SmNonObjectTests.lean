import Test262SmNonObject
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmNonObject.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var nonobjs=[false,2,Symbol.iterator];function createIterable(v){var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return v;}};};return iterable;}function f(){}for(var nonobj of nonobjs){var iterable=createIterable(nonobj);assert.throws(TypeError,()=>new Map(iterable));assert.throws(TypeError,()=>new WeakSet(iterable));assert.throws(TypeError,()=>Array.from(iterable));assert.throws(TypeError,()=>Int8Array.from(iterable));assert.throws(TypeError,()=>{var [...a]=iterable;});assert.throws(TypeError,()=>f(...iterable));assert.throws(TypeError,()=>{var g=function*(){yield* iterable;};var v=g();v.next();});}" = some true := by kernel_rfl
example : inspect "let primitives=[\"z\",false,undefined,Symbol.iterator];for(let primitive of primitives){let obj={[Symbol.iterator](){return primitive;}};assert.throws(TypeError,()=>{function* g(){yield* obj;}for(let x of g()){}});}" = some true := by kernel_rfl
example : inspect "var nonobjs=[false,2,Symbol.iterator];function createIterable(v){var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return v;}};};return iterable;}function f(){}for(var nonobj of nonobjs){var iterable=createIterable(nonobj);}" = some false := by kernel_rfl
example : inspect "var nonobjs=[{},2,Symbol.iterator];function createIterable(v){var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return v;}};};return iterable;}function f(){}for(var nonobj of nonobjs){var iterable=createIterable(nonobj);assert.throws(TypeError,()=>new Map(iterable));assert.throws(TypeError,()=>new WeakSet(iterable));assert.throws(TypeError,()=>Array.from(iterable));assert.throws(TypeError,()=>Int8Array.from(iterable));assert.throws(TypeError,()=>{var [...a]=iterable;});assert.throws(TypeError,()=>f(...iterable));assert.throws(TypeError,()=>{var g=function*(){yield* iterable;};var v=g();v.next();});}" = none := by kernel_rfl
example : inspect "var nonobjs=[false,2,Symbol.iterator];function createIterable(v){var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return v;}};};return iterable;}function f(){}for(var nonobj of nonobjs){var iterable=createIterable(nonobj);assert.throws(TypeError,()\n=>new Map(iterable));assert.throws(TypeError,()=>new WeakSet(iterable));assert.throws(TypeError,()=>Array.from(iterable));assert.throws(TypeError,()=>Int8Array.from(iterable));assert.throws(TypeError,()=>{var [...a]=iterable;});assert.throws(TypeError,()=>f(...iterable));assert.throws(TypeError,()=>{var g=function*(){yield* iterable;};var v=g();v.next();});}" = none := by kernel_rfl
example : inspect "var nonobjs=[false,2,Symbol.iterator];function createIterable(v){var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return v;}};};return iterable;}function f(){}for(var nonobj of nonobjs){var iterable=createIterable(nonobj);assert.throws(TypeError,()=>new Map(iterable));assert.throws(TypeError,()=>new WeakSet(iterable));assert.throws(TypeError,()=>Array.from(iterable));assert.throws(TypeError,()=>Int8Array.from(iterable));assert.throws(TypeError,()=>{var [. . .a]=iterable;});assert.throws(TypeError,()=>f(...iterable));assert.throws(TypeError,()=>{var g=function*(){yield* iterable;};var v=g();v.next();});}" = none := by kernel_rfl
example : inspect "var nonobjs=[false,2,Symbol.iterator];function createIterable(v){var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return v;}};};return iterable;}function f(){}for(var nonobj of nonobjs){var iterable=createIterable(nonobj);assert.throws(TypeError,()=>new Proxy(iterable));assert.throws(TypeError,()=>new WeakSet(iterable));assert.throws(TypeError,()=>Array.from(iterable));assert.throws(TypeError,()=>Int8Array.from(iterable));assert.throws(TypeError,()=>{var [...a]=iterable;});assert.throws(TypeError,()=>f(...iterable));assert.throws(TypeError,()=>{var g=function*(){yield* iterable;};var v=g();v.next();});}" = none := by kernel_rfl
example : inspect "var nonobjs=[false,2,Symbol.iterator];function createIterable(v){var iterable={};iterable[Symbol.iterator]=function(){return {next:function(){return obj;}};};return iterable;}function f(){}for(var nonobj of nonobjs){var iterable=createIterable(nonobj);assert.throws(TypeError,()=>new Map(iterable));assert.throws(TypeError,()=>new WeakSet(iterable));assert.throws(TypeError,()=>Array.from(iterable));assert.throws(TypeError,()=>Int8Array.from(iterable));assert.throws(TypeError,()=>{var [...a]=iterable;});assert.throws(TypeError,()=>f(...iterable));assert.throws(TypeError,()=>{var g=function*(){yield* iterable;};var v=g();v.next();});}" = none := by kernel_rfl
example : inspect "let primitives=[\"z\",false,undefined,Symbol.iterator];for(let primitive of primitives){let obj={[Symbol.iterator](){return primitive;}};assert.throws(TypeError,()=>{function* g(){yield\n* obj;}for(let x of g()){}});}" = none := by kernel_rfl
example : inspect "let primitives=[\"z\",false,undefined,Symbol.iterator];for(let primitive of primitives){let obj={[Symbol.iterator](){return\nprimitive;}};assert.throws(TypeError,()=>{function* g(){yield* obj;}for(let x of g()){}});}" = none := by kernel_rfl
example : inspect "let primitives=[\"z\",false,undefined,Symbol.iterator];for(let primitive of primitives){let obj={[Symbol.iterator](){return primitive;}};assert.throws(RangeError,()=>{function* g(){yield* obj;}for(let x of g()){}});}" = none := by kernel_rfl

end JsProof.Test262.SmNonObject.Tests

#print axioms JsProof.Test262.SmNonObject.Literal
#print axioms JsProof.Test262.SmNonObject.Literal.value
#print axioms JsProof.Test262.SmNonObject.primitive
#print axioms JsProof.Test262.SmNonObject.Log
#print axioms JsProof.Test262.SmNonObject.initial
#print axioms JsProof.Test262.SmNonObject.operations
#print axioms JsProof.Test262.SmNonObject.afterMethod
#print axioms JsProof.Test262.SmNonObject.afterNext
#print axioms JsProof.Test262.SmNonObject.captured
#print axioms JsProof.Test262.SmNonObject.failed_step
#print axioms JsProof.Test262.SmNonObject.spread
#print axioms JsProof.Test262.SmNonObject.context
#print axioms JsProof.Test262.SmNonObject.keyed
#print axioms JsProof.Test262.SmNonObject.no_call_to_adder
#print axioms JsProof.Test262.SmNonObject.delegate
#print axioms JsProof.Test262.SmNonObject.result
#print axioms JsProof.Test262.SmNonObject.delegated
#print axioms JsProof.Test262.SmNonObject.Consumer
#print axioms JsProof.Test262.SmNonObject.Fails
#print axioms JsProof.Test262.SmNonObject.rejected
#print axioms JsProof.Test262.SmNonObject.Program
#print axioms JsProof.Test262.SmNonObject.approved
#print axioms JsProof.Test262.SmNonObject.Runs
#print axioms JsProof.Test262.SmNonObject.approved_iff
#print axioms JsProof.Test262.SmNonObject.scan
#print axioms JsProof.Test262.SmNonObject.lex
#print axioms JsProof.Test262.SmNonObject.literal
#print axioms JsProof.Test262.SmNonObject.values
#print axioms JsProof.Test262.SmNonObject.openCheck
#print axioms JsProof.Test262.SmNonObject.built
#print axioms JsProof.Test262.SmNonObject.staticFrom
#print axioms JsProof.Test262.SmNonObject.alternatives
#print axioms JsProof.Test262.SmNonObject.fixed
#print axioms JsProof.Test262.SmNonObject.consume
#print axioms JsProof.Test262.SmNonObject.consumers
#print axioms JsProof.Test262.SmNonObject.returnNext
#print axioms JsProof.Test262.SmNonObject.returnIterator
#print axioms JsProof.Test262.SmNonObject.parse
#print axioms JsProof.Test262.SmNonObject.Pass
#print axioms JsProof.Test262.SmNonObject.verified
#print axioms JsProof.Test262.SmNonObject.Pass.replay
