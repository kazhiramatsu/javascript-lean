import Test262SmAsyncConstruct
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmAsyncConstruct.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : inspect "var f1=async function(){};var AsyncFunction=f1.constructor;var AsyncFunctionPrototype=AsyncFunction.prototype;assert.sameValue(AsyncFunction.name,'AsyncFunction');assert.sameValue(AsyncFunction.length,1);assert.sameValue(Object.getPrototypeOf(async function(){}),AsyncFunctionPrototype);assert.sameValue(AsyncFunctionPrototype.constructor,AsyncFunction);var f2=new AsyncFunction('left','right','await 1');assert.sameValue(f2.constructor,AsyncFunction);assert.sameValue(f2.length,2);assert.sameValue(Object.getPrototypeOf(f2),AsyncFunctionPrototype);var f3=AsyncFunction('target','await 1');assert.sameValue(f3.constructor,AsyncFunction);assert.sameValue(f3.length,1);assert.sameValue(Object.getPrototypeOf(f3),AsyncFunctionPrototype);var f4=new AsyncFunction('await 1');assert.sameValue(f4.constructor,AsyncFunction);assert.sameValue(f4.length,0);assert.sameValue(Object.getPrototypeOf(f4),AsyncFunctionPrototype);" = some true := by kernel_rfl
example : inspect "var f1=async function(){};var AsyncFunction=f1.constructor;var AsyncFunctionPrototype=AsyncFunction.prototype;assert.sameValue(AsyncFunction.name,'AsyncFunction');assert.sameValue(AsyncFunction.length,1);assert.sameValue(Object.getPrototypeOf(async function(){}),AsyncFunctionPrototype);assert.sameValue(AsyncFunctionPrototype.constructor,AsyncFunction);var f2=new AsyncFunction('left','right','await 1');assert.sameValue(f2.constructor,AsyncFunction);assert.sameValue(f2.length,0);assert.sameValue(Object.getPrototypeOf(f2),AsyncFunctionPrototype);var f3=AsyncFunction('target','await 1');assert.sameValue(f3.constructor,AsyncFunction);assert.sameValue(f3.length,1);assert.sameValue(Object.getPrototypeOf(f3),AsyncFunctionPrototype);var f4=new AsyncFunction('await 1');assert.sameValue(f4.constructor,AsyncFunction);assert.sameValue(f4.length,0);assert.sameValue(Object.getPrototypeOf(f4),AsyncFunctionPrototype);" = some false := by kernel_rfl
example : inspect "var f1=async function(){};var AsyncFunction=f1.constructor;var AsyncFunctionPrototype=AsyncFunction.prototype;assert.sameValue(AsyncFunction.name,'Function');assert.sameValue(AsyncFunction.length,1);assert.sameValue(Object.getPrototypeOf(async function(){}),AsyncFunctionPrototype);assert.sameValue(AsyncFunctionPrototype.constructor,AsyncFunction);var f2=new AsyncFunction('left','right','await 1');assert.sameValue(f2.constructor,AsyncFunction);assert.sameValue(f2.length,2);assert.sameValue(Object.getPrototypeOf(f2),AsyncFunctionPrototype);var f3=AsyncFunction('target','await 1');assert.sameValue(f3.constructor,AsyncFunction);assert.sameValue(f3.length,1);assert.sameValue(Object.getPrototypeOf(f3),AsyncFunctionPrototype);var f4=new AsyncFunction('await 1');assert.sameValue(f4.constructor,AsyncFunction);assert.sameValue(f4.length,0);assert.sameValue(Object.getPrototypeOf(f4),AsyncFunctionPrototype);" = some false := by kernel_rfl
example : inspect "var f1=async function(){};var AsyncFunction=f1.constructor;var AsyncFunctionPrototype=AsyncFunction.prototype;assert.sameValue(AsyncFunction.name,'AsyncFunction');assert.sameValue(AsyncFunction.length,2);assert.sameValue(Object.getPrototypeOf(async function(){}),AsyncFunctionPrototype);assert.sameValue(AsyncFunctionPrototype.constructor,AsyncFunction);var f2=new AsyncFunction('left','right','await 1');assert.sameValue(f2.constructor,AsyncFunction);assert.sameValue(f2.length,2);assert.sameValue(Object.getPrototypeOf(f2),AsyncFunctionPrototype);var f3=AsyncFunction('target','await 1');assert.sameValue(f3.constructor,AsyncFunction);assert.sameValue(f3.length,1);assert.sameValue(Object.getPrototypeOf(f3),AsyncFunctionPrototype);var f4=new AsyncFunction('await 1');assert.sameValue(f4.constructor,AsyncFunction);assert.sameValue(f4.length,0);assert.sameValue(Object.getPrototypeOf(f4),AsyncFunctionPrototype);" = some false := by kernel_rfl
example : inspect "var f1=async function(){};var AsyncFunction=f1.constructor;var AsyncFunctionPrototype=AsyncFunction.prototype;assert.sameValue(AsyncFunction.name,'AsyncFunction');assert.sameValue(AsyncFunction.length,1);assert.sameValue(Object.getPrototypeOf(async function(){}),AsyncFunctionPrototype);assert.sameValue(AsyncFunctionPrototype.constructor,AsyncFunction);var f2=new AsyncFunction('await','right','await 1');assert.sameValue(f2.constructor,AsyncFunction);assert.sameValue(f2.length,2);assert.sameValue(Object.getPrototypeOf(f2),AsyncFunctionPrototype);var f3=AsyncFunction('target','await 1');assert.sameValue(f3.constructor,AsyncFunction);assert.sameValue(f3.length,1);assert.sameValue(Object.getPrototypeOf(f3),AsyncFunctionPrototype);var f4=new AsyncFunction('await 1');assert.sameValue(f4.constructor,AsyncFunction);assert.sameValue(f4.length,0);assert.sameValue(Object.getPrototypeOf(f4),AsyncFunctionPrototype);" = none := by kernel_rfl
example : inspect "var f1=async function(){};var AsyncFunction=f1.constructor;var AsyncFunctionPrototype=AsyncFunction.prototype;assert.sameValue(AsyncFunction.name,'AsyncFunction');assert.sameValue(AsyncFunction.length,1);assert.sameValue(Object.getPrototypeOf(async function(){}),AsyncFunctionPrototype);assert.sameValue(AsyncFunctionPrototype.constructor,AsyncFunction);var f2=new AsyncFunction('left','left','await 1');assert.sameValue(f2.constructor,AsyncFunction);assert.sameValue(f2.length,2);assert.sameValue(Object.getPrototypeOf(f2),AsyncFunctionPrototype);var f3=AsyncFunction('target','await 1');assert.sameValue(f3.constructor,AsyncFunction);assert.sameValue(f3.length,1);assert.sameValue(Object.getPrototypeOf(f3),AsyncFunctionPrototype);var f4=new AsyncFunction('await 1');assert.sameValue(f4.constructor,AsyncFunction);assert.sameValue(f4.length,0);assert.sameValue(Object.getPrototypeOf(f4),AsyncFunctionPrototype);" = none := by kernel_rfl
example : inspect "var f1=async function(){};var AsyncFunction=f1.constructor;var AsyncFunctionPrototype=AsyncFunction.prototype;assert.sameValue(AsyncFunction.name,'AsyncFunction');assert.sameValue(AsyncFunction.length,1);assert.sameValue(Object.getPrototypeOf(async function(){}),AsyncFunctionPrototype);assert.sameValue(AsyncFunctionPrototype.constructor,AsyncFunction);var f2=new AsyncFunction('left','right','return 2');assert.sameValue(f2.constructor,AsyncFunction);assert.sameValue(f2.length,2);assert.sameValue(Object.getPrototypeOf(f2),AsyncFunctionPrototype);var f3=AsyncFunction('target','await 1');assert.sameValue(f3.constructor,AsyncFunction);assert.sameValue(f3.length,1);assert.sameValue(Object.getPrototypeOf(f3),AsyncFunctionPrototype);var f4=new AsyncFunction('await 1');assert.sameValue(f4.constructor,AsyncFunction);assert.sameValue(f4.length,0);assert.sameValue(Object.getPrototypeOf(f4),AsyncFunctionPrototype);" = none := by kernel_rfl
example : inspect "var f1=async function(){};var AsyncFunction=f1.constructor;var AsyncFunctionPrototype=AsyncFunction.prototype;assert.sameValue(AsyncFunction.name,'AsyncFunction');assert.sameValue(AsyncFunction.length,1);assert.sameValue(Object.getPrototypeOf(async function(){}),AsyncFunctionPrototype);assert.sameValue(AsyncFunctionPrototype.constructor,AsyncFunction);var f2=new Function('left','right','await 1');assert.sameValue(f2.constructor,AsyncFunction);assert.sameValue(f2.length,2);assert.sameValue(Object.getPrototypeOf(f2),AsyncFunctionPrototype);var f3=AsyncFunction('target','await 1');assert.sameValue(f3.constructor,AsyncFunction);assert.sameValue(f3.length,1);assert.sameValue(Object.getPrototypeOf(f3),AsyncFunctionPrototype);var f4=new AsyncFunction('await 1');assert.sameValue(f4.constructor,AsyncFunction);assert.sameValue(f4.length,0);assert.sameValue(Object.getPrototypeOf(f4),AsyncFunctionPrototype);" = none := by kernel_rfl
example : inspect "var f1=async function(){};var AsyncFunction=f1.constructor;var AsyncFunctionPrototype=AsyncFunction.prototype;assert.sameValue(AsyncFunction.name,'AsyncFunction');assert.sameValue(AsyncFunction.length,1);assert.sameValue(Object.getPrototypeOf(async function(){}),AsyncFunctionPrototype);assert.sameValue(AsyncFunctionPrototype.constructor,AsyncFunction);var f2=new AsyncFunction('left','right','await 1');assert.sameValue(f2.constructor,AsyncFunction);assert.sameValue(f2.length,2);assert.sameValue(Object.getPrototypeOf(f2),AsyncFunctionPrototype);var f3=AsyncFunction('target','await 1');assert.sameValue(f3.constructor,AsyncFunction);assert.sameValue(f3.length,1);assert.sameValue(Object.getPrototypeOf(f3),AsyncFunctionPrototype);var f4=new AsyncFunction('await 1');assert.sameValue(f2.constructor,AsyncFunction);assert.sameValue(f4.length,0);assert.sameValue(Object.getPrototypeOf(f4),AsyncFunctionPrototype);" = none := by kernel_rfl
example : inspect "var f1=async\nfunction(){};var AsyncFunction=f1.constructor;var AsyncFunctionPrototype=AsyncFunction.prototype;assert.sameValue(AsyncFunction.name,'AsyncFunction');assert.sameValue(AsyncFunction.length,1);assert.sameValue(Object.getPrototypeOf(async function(){}),AsyncFunctionPrototype);assert.sameValue(AsyncFunctionPrototype.constructor,AsyncFunction);var f2=new AsyncFunction('left','right','await 1');assert.sameValue(f2.constructor,AsyncFunction);assert.sameValue(f2.length,2);assert.sameValue(Object.getPrototypeOf(f2),AsyncFunctionPrototype);var f3=AsyncFunction('target','await 1');assert.sameValue(f3.constructor,AsyncFunction);assert.sameValue(f3.length,1);assert.sameValue(Object.getPrototypeOf(f3),AsyncFunctionPrototype);var f4=new AsyncFunction('await 1');assert.sameValue(f4.constructor,AsyncFunction);assert.sameValue(f4.length,0);assert.sameValue(Object.getPrototypeOf(f4),AsyncFunctionPrototype);" = none := by kernel_rfl
example : inspect "var f1=async function(){};var AsyncFunction=f1.constructor;var AsyncFunctionPrototype=AsyncFunction.prototype;assert.sameValue(AsyncFunction.name,'AsyncFunction');assert.sameValue(AsyncFunction.length,1);assert.sameValue(Object.getPrototypeOf(async function(){}),AsyncFunctionPrototype);assert.sameValue(AsyncFunctionPrototype.constructor,AsyncFunction);var f2=new AsyncFunction('left','right','await 1');assert.sameValue(f2.constructor,AsyncFunction);assert.sameValue(f2.length,2);assert.sameValue(Object.getPrototypeOf(f2),AsyncFunctionPrototype);var f3=AsyncFunction('target','await 1');assert.sameValue(f3.constructor,AsyncFunction);assert.sameValue(f3.length,1);assert.sameValue(Object.getPrototypeOf(f3),AsyncFunctionPrototype);var f4=new AsyncFunction('await 1');assert.sameValue(f4.constructor,AsyncFunction);assert.sameValue(f4.length,0);assert.sameValue(Object.getPrototypeOf(f4),AsyncFunctionPrototype);f2();" = none := by kernel_rfl

end JsProof.Test262.SmAsyncConstruct.Tests

#print axioms JsProof.Test262.SmAsyncConstruct.ctor
#print axioms JsProof.Test262.SmAsyncConstruct.proto
#print axioms JsProof.Test262.SmAsyncConstruct.constructor
#print axioms JsProof.Test262.SmAsyncConstruct.parent
#print axioms JsProof.Test262.SmAsyncConstruct.initial
#print axioms JsProof.Test262.SmAsyncConstruct.Ready
#print axioms JsProof.Test262.SmAsyncConstruct.roots
#print axioms JsProof.Test262.SmAsyncConstruct.Ready.graph
#print axioms JsProof.Test262.SmAsyncConstruct.closure
#print axioms JsProof.Test262.SmAsyncConstruct.next
#print axioms JsProof.Test262.SmAsyncConstruct.Ready.after
#print axioms JsProof.Test262.SmAsyncConstruct.Record
#print axioms JsProof.Test262.SmAsyncConstruct.Ready.allocate
#print axioms JsProof.Test262.SmAsyncConstruct.Record.frame
#print axioms JsProof.Test262.SmAsyncConstruct.lex
#print axioms JsProof.Test262.SmAsyncConstruct.Via
#print axioms JsProof.Test262.SmAsyncConstruct.Via.target
#print axioms JsProof.Test262.SmAsyncConstruct.target
#print axioms JsProof.Test262.SmAsyncConstruct.effective
#print axioms JsProof.Test262.SmAsyncConstruct.Build
#print axioms JsProof.Test262.SmAsyncConstruct.Build.legal
#print axioms JsProof.Test262.SmAsyncConstruct.Program
#print axioms JsProof.Test262.SmAsyncConstruct.literal
#print axioms JsProof.Test262.SmAsyncConstruct.eqPrefix
#print axioms JsProof.Test262.SmAsyncConstruct.inherits
#print axioms JsProof.Test262.SmAsyncConstruct.lengthOf
#print axioms JsProof.Test262.SmAsyncConstruct.prototype
#print axioms JsProof.Test262.SmAsyncConstruct.head
#print axioms JsProof.Test262.SmAsyncConstruct.body
#print axioms JsProof.Test262.SmAsyncConstruct.arguments
#print axioms JsProof.Test262.SmAsyncConstruct.row
#print axioms JsProof.Test262.SmAsyncConstruct.parse
#print axioms JsProof.Test262.SmAsyncConstruct.Build.chunks
#print axioms JsProof.Test262.SmAsyncConstruct.Build.parts
#print axioms JsProof.Test262.SmAsyncConstruct.Build.args
#print axioms JsProof.Test262.SmAsyncConstruct.Build.source
#print axioms JsProof.Test262.SmAsyncConstruct.Build.signature
#print axioms JsProof.Test262.SmAsyncConstruct.evalAll
#print axioms JsProof.Test262.SmAsyncConstruct.convertAll
#print axioms JsProof.Test262.SmAsyncConstruct.Build.prepared
#print axioms JsProof.Test262.SmAsyncConstruct.expected
#print axioms JsProof.Test262.SmAsyncConstruct.count_iff
#print axioms JsProof.Test262.SmAsyncConstruct.Build.approved
#print axioms JsProof.Test262.SmAsyncConstruct.Created
#print axioms JsProof.Test262.SmAsyncConstruct.created_iff
#print axioms JsProof.Test262.SmAsyncConstruct.Executed
#print axioms JsProof.Test262.SmAsyncConstruct.executes_iff
#print axioms JsProof.Test262.SmAsyncConstruct.Executed.size
#print axioms JsProof.Test262.SmAsyncConstruct.Executed.frame
#print axioms JsProof.Test262.SmAsyncConstruct.Executed.retained
#print axioms JsProof.Test262.SmAsyncConstruct.first
#print axioms JsProof.Test262.SmAsyncConstruct.second
#print axioms JsProof.Test262.SmAsyncConstruct.approved
#print axioms JsProof.Test262.SmAsyncConstruct.Runs
#print axioms JsProof.Test262.SmAsyncConstruct.approved_iff
#print axioms JsProof.Test262.SmAsyncConstruct.Pass
#print axioms JsProof.Test262.SmAsyncConstruct.verified
#print axioms JsProof.Test262.SmAsyncConstruct.Pass.replay
