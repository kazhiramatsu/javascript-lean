import Test262ErmState
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErmState.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : Program.empty.schedule = [.complete 1,.complete 0,.observe] := by kernel_rfl
example : fire {world := ResourceEffect.realm .async} .observe = none := by kernel_rfl
example : approved (.getters ⟨3,25⟩ true ⟨11,2⟩ false) = true := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestEmpty(){let stack=new AsyncDisposableStack();assert.sameValue(await stack.disposeAsync(),undefined);};await TestEmpty();});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestEnded(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 7;}};stack.use(disposable);await stack.disposeAsync();assert.sameValue(stack.disposed,true,'state');};await TestEnded();async function TestLive(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 8;}};stack.use(disposable);assert.sameValue(stack.disposed,false,'state');};await TestLive();});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestEnded(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 7;}};stack.use(disposable);await stack.disposeAsync();assert.sameValue(stack.disposed,true,'state');};await TestEnded();async function TestEnded(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 8;}};stack.use(disposable);assert.sameValue(stack.disposed,false,'state');};await TestEnded();});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestEmpty(){let stack=new AsyncDisposableStack();assert.sameValue(await stack.disposeAsync(),null);};await TestEmpty();});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestEmpty(){let stack=new AsyncDisposableStack();assert.sameValue(stack.disposeAsync(),undefined);};await TestEmpty();});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestEnded(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 7;}};stack.use(disposable);stack.disposeAsync();assert.sameValue(stack.disposed,true,'state');};await TestEnded();async function TestLive(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 8;}};stack.use(disposable);assert.sameValue(stack.disposed,false,'state');};await TestLive();});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestEmpty(){let stack=new AsyncDisposableStack();assert.sameValue(await stack.dispose(),undefined);};await TestEmpty();});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestEnded(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 7;}};stack.use(disposable);await stack.dispose();assert.sameValue(stack.disposed,true,'state');};await TestEnded();async function TestLive(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 8;}};stack.use(disposable);assert.sameValue(stack.disposed,false,'state');};await TestLive();});" = none := by kernel_rfl
example : inspect "asyncTest(async\nfunction(){async function TestEmpty(){let stack=new AsyncDisposableStack();assert.sameValue(await stack.disposeAsync(),undefined);};await TestEmpty();});" = none := by kernel_rfl
example : inspect "asyncTest(async\nfunction(){async function TestEnded(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 7;}};stack.use(disposable);await stack.disposeAsync();assert.sameValue(stack.disposed,true,'state');};await TestEnded();async function TestLive(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 8;}};stack.use(disposable);assert.sameValue(stack.disposed,false,'state');};await TestLive();});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestEmpty(){let stack=new AsyncDisposableStack();assert.sameValue(await stack.disposeAsync(),undefined);};await Other();});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestEmpty(){let stack=new DisposableStack();assert.sameValue(await stack.disposeAsync(),undefined);};await TestEmpty();});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestEnded(){let stack=new DisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 7;}};stack.use(disposable);await stack.disposeAsync();assert.sameValue(stack.disposed,true,'state');};await TestEnded();async function TestLive(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 8;}};stack.use(disposable);assert.sameValue(stack.disposed,false,'state');};await TestLive();});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestEnded(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 7;}};stack.use(disposable);await stack.disposeAsync();assert.sameValue(stack.disposed,false,'state');};await TestEnded();async function TestLive(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 8;}};stack.use(disposable);assert.sameValue(stack.disposed,false,'state');};await TestLive();});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestEnded(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 7;}};stack.use(disposable);await stack.disposeAsync();assert.sameValue(stack.disposed,true,'state');};await TestEnded();async function TestLive(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 8;}};stack.use(disposable);assert.sameValue(stack.disposed,true,'state');};await TestLive();});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestEnded(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return\n7;}};stack.use(disposable);await stack.disposeAsync();assert.sameValue(stack.disposed,true,'state');};await TestEnded();async function TestLive(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 8;}};stack.use(disposable);assert.sameValue(stack.disposed,false,'state');};await TestLive();});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestEmpty(){let stack=new AsyncDisposableStack();assert.notSameValue(await stack.disposeAsync(),undefined);};await TestEmpty();});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestEnded(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 7;}};stack.use(disposable);await stack.disposeAsync();assert.notSameValue(stack.disposed,true,'state');};await TestEnded();async function TestLive(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 8;}};stack.use(disposable);assert.sameValue(stack.disposed,false,'state');};await TestLive();});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestEnded(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.dispose](){return 7;}};stack.use(disposable);await stack.disposeAsync();assert.sameValue(stack.disposed,true,'state');};await TestEnded();async function TestLive(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 8;}};stack.use(disposable);assert.sameValue(stack.disposed,false,'state');};await TestLive();});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestEnded(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 7;}};x.use(disposable);await stack.disposeAsync();assert.sameValue(stack.disposed,true,'state');};await TestEnded();async function TestLive(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 8;}};stack.use(disposable);assert.sameValue(stack.disposed,false,'state');};await TestLive();});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestEnded(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 7;}};stack.use(disposable);await stack.disposeAsync();assert.sameValue(stack.name,true,'state');};await TestEnded();async function TestLive(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 8;}};stack.use(disposable);assert.sameValue(stack.disposed,false,'state');};await TestLive();});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestEnded(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 7;}};stack.use(disposable);await stack.disposeAsync();assert.sameValue(stack.disposed,true,'state');};await TestEnded();async function TestLive(){let stack=new AsyncDisposableStack();const disposable={value:5,[Symbol.asyncDispose](){return 8;}};stack.use(disposable);assert.sameValue(stack.disposed,false,'state');};await TestEnded();});" = none := by kernel_rfl

end JsProof.Test262.ErmState.Tests

#print axioms JsProof.Test262.ErmState.fire
#print axioms JsProof.Test262.ErmState.fired
#print axioms JsProof.Test262.ErmState.returned
#print axioms JsProof.Test262.ErmState.fulfilled
#print axioms JsProof.Test262.ErmState.lex
#print axioms JsProof.Test262.ErmState.Program
#print axioms JsProof.Test262.ErmState.Program.schedule
#print axioms JsProof.Test262.ErmState.Program.first
#print axioms JsProof.Test262.ErmState.names
#print axioms JsProof.Test262.ErmState.ops
#print axioms JsProof.Test262.ErmState.enter
#print axioms JsProof.Test262.ErmState.caller
#print axioms JsProof.Test262.ErmState.prepare
#print axioms JsProof.Test262.ErmState.wait
#print axioms JsProof.Test262.ErmState.prepared
#print axioms JsProof.Test262.ErmState.Waited
#print axioms JsProof.Test262.ErmState.waited
#print axioms JsProof.Test262.ErmState.live
#print axioms JsProof.Test262.ErmState.still_open
#print axioms JsProof.Test262.ErmState.second
#print axioms JsProof.Test262.ErmState.Outcome
#print axioms JsProof.Test262.ErmState.Post
#print axioms JsProof.Test262.ErmState.run
#print axioms JsProof.Test262.ErmState.approved
#print axioms JsProof.Test262.ErmState.Execution
#print axioms JsProof.Test262.ErmState.executed
#print axioms JsProof.Test262.ErmState.Runs
#print axioms JsProof.Test262.ErmState.approved_iff
#print axioms JsProof.Test262.ErmState.both_getters
#print axioms JsProof.Test262.ErmState.Decode.introCall
#print axioms JsProof.Test262.ErmState.Decode.returnCall
#print axioms JsProof.Test262.ErmState.Decode.empty
#print axioms JsProof.Test262.ErmState.Decode.resource
#print axioms JsProof.Test262.ErmState.Decode.body
#print axioms JsProof.Test262.ErmState.parse
#print axioms JsProof.Test262.ErmState.Pass
#print axioms JsProof.Test262.ErmState.verified
#print axioms JsProof.Test262.ErmState.Pass.replay
