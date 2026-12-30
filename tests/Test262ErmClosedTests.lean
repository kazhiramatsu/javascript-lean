import Test262ErmClosed
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErmClosed.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : schedule.length = 7 := by kernel_rfl
example : (awake 2 {world := ResourceEffect.realm .async}).isSome = false := by kernel_rfl
example : (ResourceQueue.dispatch {world := ResourceEffect.realm .async} ResourcePromise.success (.checkType 21 1)).isSome = false := by kernel_rfl
example : (ResourceQueue.dispatch {world := ResourceEffect.realm .async} (.rejected (.object 12)) (.checkType 21 1)).isSome = false := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();await stack.disposeAsync();stack.adopt(8,function(v){return v});};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();await stack.disposeAsync();stack.defer(()=>{});};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();await stack.disposeAsync();let newStack=stack.move();};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 2;}};await stack.disposeAsync();stack.use(disposable);};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();await stack.disposeAsync();stack.adopt(8,function(v){return\nv});};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();await stack.disposeAsync();stack.adopt(8,function(v){return w});};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();await stack.disposeAsync();stack.adopt(65536,function(v){return v});};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();await stack.disposeAsync();stack.adopt(8,function(v){return v});};await assert.throwsAsync(TypeError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();await stack.disposeAsync();other.adopt(8,function(v){return v});};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();await stack.disposeAsync(1);stack.adopt(8,function(v){return v});};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();stack.disposeAsync();stack.defer(()=>{});};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();await stack.disposeAsync();stack.defer(()=>{});};assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async\nfunction(){async function TestFixture(){let stack = new AsyncDisposableStack();await stack.disposeAsync();stack.defer(()=>{});};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async\nfunction TestFixture(){let stack = new AsyncDisposableStack();await stack.disposeAsync();stack.defer(()=>{});};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();await stack.disposeAsync();stack.defer(()\n=>{});};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();await stack.disposeAsync();stack.defer(()=>{});};await assert.throwsAsync(ReferenceError,()\n=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();await stack.disposeAsync();stack.defer(()=>{});};await assert.throwsAsync(ReferenceError,()=>TestOther(),'probe');});" = none := by kernel_rfl
example : inspect "otherTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();await stack.disposeAsync();stack.defer(()=>{});};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function stack(){let stack = new AsyncDisposableStack();await stack.disposeAsync();stack.defer(()=>{});};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();await stack.disposeAsync();let stack=stack.move();};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();await stack.disposeAsync();let newStack=stack.move(1);};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();await stack.disposeAsync();let newStack=stack.invalid();};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();const disposable={value:5,[Symbol.dispose](){return 2;}};await stack.disposeAsync();stack.use(disposable);};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 2;}};await stack.disposeAsync();stack.use(second);};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return\n2;}};await stack.disposeAsync();stack.use(disposable);};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();const disposable={value:5,[Symbol.disposed](){return 2;}};await stack.disposeAsync();stack.use(disposable);};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function Error(){let stack = new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 2;}};await stack.disposeAsync();stack.use(disposable);};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function asyncTest(){let stack = new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 2;}};await stack.disposeAsync();stack.use(disposable);};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 2;}};await stack.disposeAsync();stack.disposeAsync();stack.use(disposable);};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 2;}};await stack.disposeAsync();stack.use(disposable);};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');});extra();" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestFixture(){let stack = new AsyncDisposableStack();await stack.disposeAsync();let newStack=stack.move();};await assert.throwsAsync(ReferenceError,()=>TestFixture(),'probe');})" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function Test262Error(){let stack = new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 2;}};await stack.disposeAsync();stack.use(disposable);};await assert.throwsAsync(ReferenceError,()=>Test262Error(),'probe');});" = none := by kernel_rfl

end JsProof.Test262.ErmClosed.Tests

#print axioms JsProof.Test262.ErmClosed.Op
#print axioms JsProof.Test262.ErmClosed.Op.names
#print axioms JsProof.Test262.ErmClosed.Op.setup
#print axioms JsProof.Test262.ErmClosed.Op.method
#print axioms JsProof.Test262.ErmClosed.Op.args
#print axioms JsProof.Test262.ErmClosed.Fails
#print axioms JsProof.Test262.ErmClosed.denied
#print axioms JsProof.Test262.ErmClosed.Op.reject
#print axioms JsProof.Test262.ErmClosed.Failed
#print axioms JsProof.Test262.ErmClosed.failed
#print axioms JsProof.Test262.ErmClosed.Caller
#print axioms JsProof.Test262.ErmClosed.caller
#print axioms JsProof.Test262.ErmClosed.listen
#print axioms JsProof.Test262.ErmClosed.listening
#print axioms JsProof.Test262.ErmClosed.awake
#print axioms JsProof.Test262.ErmClosed.resumed
#print axioms JsProof.Test262.ErmClosed.checker
#print axioms JsProof.Test262.ErmClosed.lex
#print axioms JsProof.Test262.ErmClosed.root
#print axioms JsProof.Test262.ErmClosed.Pending
#print axioms JsProof.Test262.ErmClosed.outcome
#print axioms JsProof.Test262.ErmClosed.outcome_iff
#print axioms JsProof.Test262.ErmClosed.start
#print axioms JsProof.Test262.ErmClosed.schedule
#print axioms JsProof.Test262.ErmClosed.Post
#print axioms JsProof.Test262.ErmClosed.Brand
#print axioms JsProof.Test262.ErmClosed.finish
#print axioms JsProof.Test262.ErmClosed.run
#print axioms JsProof.Test262.ErmClosed.Prepared
#print axioms JsProof.Test262.ErmClosed.prepared
#print axioms JsProof.Test262.ErmClosed.Completed
#print axioms JsProof.Test262.ErmClosed.completed
#print axioms JsProof.Test262.ErmClosed.Runs
#print axioms JsProof.Test262.ErmClosed.approved
#print axioms JsProof.Test262.ErmClosed.approved_iff
#print axioms JsProof.Test262.ErmClosed.Runs.done
#print axioms JsProof.Test262.ErmClosed.Program
#print axioms JsProof.Test262.ErmClosed.Decode.asyncHead
#print axioms JsProof.Test262.ErmClosed.Decode.harness
#print axioms JsProof.Test262.ErmClosed.Decode.close
#print axioms JsProof.Test262.ErmClosed.Decode.post
#print axioms JsProof.Test262.ErmClosed.Decode.body
#print axioms JsProof.Test262.ErmClosed.Decode.wrapped
#print axioms JsProof.Test262.ErmClosed.parse
#print axioms JsProof.Test262.ErmClosed.Pass
#print axioms JsProof.Test262.ErmClosed.verified
#print axioms JsProof.Test262.ErmClosed.Pass.replay
