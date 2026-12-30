import Test262ErmOrder
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErmOrder.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : arrow ⟨0,.undef,[]⟩ = true := by kernel_rfl
example : arrow ⟨0,.undef,[.undef]⟩ = false := by kernel_rfl
example : arrow ⟨0,.object 1,[]⟩ = false := by kernel_rfl
example : (Action.twice false true ⟨1,2⟩ ⟨3,4⟩).schedule = [.dispose 2,.complete 0,.dispose 2,.observe] := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const disposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(7);}};stack.use(disposable);await stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[7]);});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){let deferValuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();stack.defer(()=>deferValuesNormal.push(14));const disposable={value:2,[Symbol.asyncDispose](){deferValuesNormal.push(7);}};stack.use(disposable);stack.defer(()=>deferValuesNormal.push(15));await stack.disposeAsync();};await TestResource();assert.compareArray(deferValuesNormal,[15,7,14]);});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();stack.adopt(14,function(v){valuesNormal.push(v)});const disposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(7);}};stack.use(disposable);stack.adopt(15,function(v){valuesNormal.push(v)});await stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[15,7,14]);});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const firstDisposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(8);}};const secondDisposable={value:3,[Symbol.asyncDispose](){valuesNormal.push(9);}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();await newStack.disposeAsync();assert.sameValue(newStack.disposed,true,'flag');await newStack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[9,8]);});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const firstDisposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(8);}};const secondDisposable={value:3,[Symbol.asyncDispose](){valuesNormal.push(9);}};stack.use(firstDisposable);stack.use(secondDisposable);stack.disposeAsync();assert.sameValue(stack.disposed,true,'flag');stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[9,8]);});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const disposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(7);}};stack.use(disposable);await stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[5]);});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const disposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(7);}};stack.use(disposable);await stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[7,7]);});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const disposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(7);}};stack.use(disposable);await stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[7,8,9,10,11]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const disposable={value:2,[Symbol.dispose](){valuesNormal.push(7);}};stack.use(disposable);await stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[7]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const disposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(7);}};stack.use(missing);await stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[7]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const disposable={value:2,[Symbol.asyncDispose](){deferValuesNormal.push(7);}};stack.use(disposable);await stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[7]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const disposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(7);}};stack.use(disposable);await stack.disposeAsync();};await TestResource();assert.compareArray(unrelated,[7]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async\nfunction TestResource(){let stack=new AsyncDisposableStack();const disposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(7);}};stack.use(disposable);await stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[7]);});" = none := by kernel_rfl
example : inspect "Test262Error(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const disposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(7);}};stack.use(disposable);await stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[7]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const disposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(7);}};stack.use(disposable);await stack.disposeAsync();};await TestOther();assert.compareArray(valuesNormal,[7]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new DisposableStack();const disposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(7);}};stack.use(disposable);await stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[7]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const disposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(7);}};stack.use(disposable);await stack.disposeAsync();};await TestResource();assert.sameValue(valuesNormal,[7]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const disposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(7);}};stack.use(disposable);stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[7]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let deferValuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();stack.defer(()=>deferValuesNormal.push(14));const disposable={value:2,[Symbol.asyncDispose](){deferValuesNormal.push(7);}};stack.use(disposable);stack.defer(()=>deferValuesNormal.push(15));await stack.disposeAsync();};await TestResource();assert.compareArray(deferValuesNormal,[14,7,15]);});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){let deferValuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();stack.defer(()=>deferValuesNormal.push(14));const disposable={value:2,[Symbol.asyncDispose](){deferValuesNormal.push(7);}};stack.use(disposable);stack.defer(()=>deferValuesNormal.push(15));await stack.disposeAsync();};await TestResource();assert.compareArray(deferValuesNormal,[15,7,7]);});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){let deferValuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();stack.defer(()\n=>deferValuesNormal.push(14));const disposable={value:2,[Symbol.asyncDispose](){deferValuesNormal.push(7);}};stack.use(disposable);stack.defer(()=>deferValuesNormal.push(15));await stack.disposeAsync();};await TestResource();assert.compareArray(deferValuesNormal,[15,7,14]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let deferValuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();stack.defer(()=>valuesNormal.push(14));const disposable={value:2,[Symbol.asyncDispose](){deferValuesNormal.push(7);}};stack.use(disposable);stack.defer(()=>deferValuesNormal.push(15));await stack.disposeAsync();};await TestResource();assert.compareArray(deferValuesNormal,[15,7,14]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let deferValuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();stack.adopt(()=>deferValuesNormal.push(14));const disposable={value:2,[Symbol.asyncDispose](){deferValuesNormal.push(7);}};stack.use(disposable);stack.defer(()=>deferValuesNormal.push(15));await stack.disposeAsync();};await TestResource();assert.compareArray(deferValuesNormal,[15,7,14]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let deferValuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();stack.defer(()=>deferValuesNormal.push(14));const disposable={value:2,[Symbol.asyncDispose](){deferValuesNormal.push(7);}};stack.use(disposable);stack.defer(()=>deferValuesNormal.push(14));await stack.disposeAsync();};await TestResource();assert.compareArray(deferValuesNormal,[15,7,14]);});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();stack.adopt(14,function(v){valuesNormal.push(v)});const disposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(7);}};stack.use(disposable);stack.adopt(15,function(v){valuesNormal.push(v)});await stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[7,15,14]);});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();stack.adopt(14,function(v){valuesNormal.push(a)});const disposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(7);}};stack.use(disposable);stack.adopt(15,function(v){valuesNormal.push(v)});await stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[15,7,14]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();stack.adopt(14,function(t){valuesNormal.push(v)});const disposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(7);}};stack.use(disposable);stack.adopt(15,function(v){valuesNormal.push(v)});await stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[15,7,14]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();stack.adopt(14,function(v){valuesNormal.push(v)});const disposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(7);}};stack.use(disposable);stack.defer(15,function(v){valuesNormal.push(v)});await stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[15,7,14]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();stack.adopt(31,function(v){valuesNormal.push(v)});const disposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(7);}};stack.use(disposable);stack.adopt(15,function(v){valuesNormal.push(v)});await stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[15,7,14]);});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const firstDisposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(8);}};const secondDisposable={value:3,[Symbol.asyncDispose](){valuesNormal.push(9);}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();await newStack.disposeAsync();assert.sameValue(newStack.disposed,false,'flag');await newStack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[9,8]);});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const firstDisposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(8);}};const secondDisposable={value:3,[Symbol.asyncDispose](){valuesNormal.push(9);}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();await stack.disposeAsync();assert.sameValue(newStack.disposed,true,'flag');await newStack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[9,8]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const firstDisposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(8);}};const secondDisposable={value:3,[Symbol.asyncDispose](){valuesNormal.push(9);}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=extra.move();await newStack.disposeAsync();assert.sameValue(newStack.disposed,true,'flag');await newStack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[9,8]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const firstDisposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(8);}};const secondDisposable={value:3,[Symbol.asyncDispose](){valuesNormal.push(9);}};stack.use(firstDisposable);stack.use(secondDisposable);let stack=stack.move();await newStack.disposeAsync();assert.sameValue(newStack.disposed,true,'flag');await newStack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[9,8]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const firstDisposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(8);}};const secondDisposable={value:3,[Symbol.asyncDispose](){valuesNormal.push(9);}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();newStack.disposeAsync();assert.sameValue(newStack.disposed,true,'flag');await newStack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[9,8]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const firstDisposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(8);}};const secondDisposable={value:3,[Symbol.asyncDispose](){valuesNormal.push(9);}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();await newStack.disposeAsync();assert.sameValue(newStack.disposed,true,'flag');await newStack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[8,9]);});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const firstDisposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(8);}};const secondDisposable={value:3,[Symbol.asyncDispose](){valuesNormal.push(9);}};stack.use(firstDisposable);stack.use(secondDisposable);stack.disposeAsync();assert.sameValue(stack.disposed,false,'flag');stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[9,8]);});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const firstDisposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(8);}};const secondDisposable={value:3,[Symbol.asyncDispose](){valuesNormal.push(9);}};stack.use(firstDisposable);stack.use(secondDisposable);stack.disposeAsync();assert.sameValue(stack.disposed,true,'flag');stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[9]);});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const firstDisposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(8);}};const secondDisposable={value:3,[Symbol.asyncDispose](){valuesNormal.push(9);}};stack.use(firstDisposable);stack.use(secondDisposable);await stack.disposeAsync();assert.sameValue(stack.disposed,true,'flag');stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[9,8]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const firstDisposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(8);}};const secondDisposable={value:3,[Symbol.asyncDispose](){valuesNormal.push(9);}};stack.use(secondDisposable);stack.use(secondDisposable);stack.disposeAsync();assert.sameValue(stack.disposed,true,'flag');stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[9,8]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const firstDisposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(8);}};const secondDisposable={value:3,[Symbol.asyncDispose](){valuesNormal.push(9);}};stack.use(firstDisposable);stack.use(secondDisposable);stack.disposeAsync();assert.sameValue(stack.isDisposed,true,'flag');stack.disposeAsync();};await TestResource();assert.compareArray(valuesNormal,[9,8]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let valuesNormal=[];async function TestResource(){let stack=new AsyncDisposableStack();const firstDisposable={value:2,[Symbol.asyncDispose](){valuesNormal.push(8);}};const secondDisposable={value:3,[Symbol.asyncDispose](){valuesNormal.push(9);}};stack.use(firstDisposable);stack.use(secondDisposable);stack.disposeAsync();assert.sameValue(stack.disposed,true,'flag');await TestResource();assert.compareArray(valuesNormal,[9,8]);});" = none := by kernel_rfl

end JsProof.Test262.ErmOrder.Tests

#print axioms JsProof.Test262.ErmOrder.Method
#print axioms JsProof.Test262.ErmOrder.Method.bind
#print axioms JsProof.Test262.ErmOrder.Action
#print axioms JsProof.Test262.ErmOrder.Program
#print axioms JsProof.Test262.ErmOrder.Action.names
#print axioms JsProof.Test262.ErmOrder.Action.receiver
#print axioms JsProof.Test262.ErmOrder.add
#print axioms JsProof.Test262.ErmOrder.Action.ops
#print axioms JsProof.Test262.ErmOrder.root
#print axioms JsProof.Test262.ErmOrder.setup
#print axioms JsProof.Test262.ErmOrder.established
#print axioms JsProof.Test262.ErmOrder.Program.expectedLog
#print axioms JsProof.Test262.ErmOrder.Action.schedule
#print axioms JsProof.Test262.ErmOrder.arrow
#print axioms JsProof.Test262.ErmOrder.invoke
#print axioms JsProof.Test262.ErmOrder.Called
#print axioms JsProof.Test262.ErmOrder.called
#print axioms JsProof.Test262.ErmOrder.advance
#print axioms JsProof.Test262.ErmOrder.Segment
#print axioms JsProof.Test262.ErmOrder.segment
#print axioms JsProof.Test262.ErmOrder.getter
#print axioms JsProof.Test262.ErmOrder.fetched
#print axioms JsProof.Test262.ErmOrder.begin
#print axioms JsProof.Test262.ErmOrder.Started
#print axioms JsProof.Test262.ErmOrder.started
#print axioms JsProof.Test262.ErmOrder.again
#print axioms JsProof.Test262.ErmOrder.repeated
#print axioms JsProof.Test262.ErmOrder.join
#print axioms JsProof.Test262.ErmOrder.listen
#print axioms JsProof.Test262.ErmOrder.installed
#print axioms JsProof.Test262.ErmOrder.Saved
#print axioms JsProof.Test262.ErmOrder.resume
#print axioms JsProof.Test262.ErmOrder.resumed
#print axioms JsProof.Test262.ErmOrder.nextClose
#print axioms JsProof.Test262.ErmOrder.moved
#print axioms JsProof.Test262.ErmOrder.timing
#print axioms JsProof.Test262.ErmOrder.verify
#print axioms JsProof.Test262.ErmOrder.verifiedLog
#print axioms JsProof.Test262.ErmOrder.react
#print axioms JsProof.Test262.ErmOrder.step
#print axioms JsProof.Test262.ErmOrder.Step
#print axioms JsProof.Test262.ErmOrder.step_iff
#print axioms JsProof.Test262.ErmOrder.drain
#print axioms JsProof.Test262.ErmOrder.Trace
#print axioms JsProof.Test262.ErmOrder.trace_iff
#print axioms JsProof.Test262.ErmOrder.receipt
#print axioms JsProof.Test262.ErmOrder.Returns
#print axioms JsProof.Test262.ErmOrder.Post
#print axioms JsProof.Test262.ErmOrder.run
#print axioms JsProof.Test262.ErmOrder.approved
#print axioms JsProof.Test262.ErmOrder.Runs
#print axioms JsProof.Test262.ErmOrder.approved_iff
#print axioms JsProof.Test262.ErmOrder.compared_at
#print axioms JsProof.Test262.ErmOrder.client
#print axioms JsProof.Test262.ErmOrder.Compared
#print axioms JsProof.Test262.ErmOrder.comparison
#print axioms JsProof.Test262.ErmOrder.overlapping
#print axioms JsProof.Test262.ErmOrder.waited
#print axioms JsProof.Test262.ErmOrder.compare_index
#print axioms JsProof.Test262.ErmOrder.lex
#print axioms JsProof.Test262.ErmOrder.Decode.push
#print axioms JsProof.Test262.ErmOrder.Decode.method
#print axioms JsProof.Test262.ErmOrder.Decode.dispose
#print axioms JsProof.Test262.ErmOrder.Decode.assertion
#print axioms JsProof.Test262.ErmOrder.Decode.around
#print axioms JsProof.Test262.ErmOrder.Decode.aroundBody
#print axioms JsProof.Test262.ErmOrder.Decode.pairBody
#print axioms JsProof.Test262.ErmOrder.Decode.action
#print axioms JsProof.Test262.ErmOrder.Decode.expected
#print axioms JsProof.Test262.ErmOrder.Decode.program
#print axioms JsProof.Test262.ErmOrder.parse
#print axioms JsProof.Test262.ErmOrder.Pass
#print axioms JsProof.Test262.ErmOrder.verified
#print axioms JsProof.Test262.ErmOrder.Pass.replay
