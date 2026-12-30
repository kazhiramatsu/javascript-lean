import Test262ErmLocal
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErmLocal.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)

example : inspect false "function TestAlpha(){let stack = new AsyncDisposableStack();stack.adopt(11,38);};assert.throws(TypeError,()=>TestAlpha(),'test Alpha');" = some true := by kernel_rfl
example : inspect false "function TestBeta(){let stack = new AsyncDisposableStack();stack.defer(29);};assert.throws(TypeError,()=>TestBeta(),'test Beta');" = some true := by kernel_rfl
example : inspect false "function TestGamma(){let stack = new AsyncDisposableStack();stack.use(27);};assert.throws(TypeError,()=>TestGamma(),'test Gamma');" = some true := by kernel_rfl
example : inspect false "function TestBad0(){let stack = new AsyncDisposableStack();const disposable={value:23,[Symbol.asyncDispose]:null,};stack.use(disposable);};assert.throws(TypeError,()=>TestBad0(),'test Bad0');" = some true := by kernel_rfl
example : inspect false "function TestBad1(){let stack = new AsyncDisposableStack();const disposable={value:23,[Symbol.asyncDispose]:undefined,};stack.use(disposable);};assert.throws(TypeError,()=>TestBad1(),'test Bad1');" = some true := by kernel_rfl
example : inspect false "function TestBad2(){let stack = new AsyncDisposableStack();const disposable={value:23,[Symbol.asyncDispose]:39,};stack.use(disposable);};assert.throws(TypeError,()=>TestBad2(),'test Bad2');" = some true := by kernel_rfl
example : inspect false "function TestAlpha(){let stack = new AsyncDisposableStack();stack.adopt(11,38);};assert.throws(TypeError,()=>TestAlpha(),'test Alpha');\nfunction TestBeta(){let stack = new AsyncDisposableStack();stack.defer(29);};assert.throws(TypeError,()=>TestBeta(),'test Beta');" = some true := by kernel_rfl
example : inspect false "function TestGamma(){let stack = new AsyncDisposableStack();stack.use(27);};assert.throws(TypeError,()=>TestGamma(),'test Gamma');\nfunction TestBad0(){let stack = new AsyncDisposableStack();const disposable={value:23,[Symbol.asyncDispose]:null,};stack.use(disposable);};assert.throws(TypeError,()=>TestBad0(),'test Bad0');\nfunction TestBad1(){let stack = new AsyncDisposableStack();const disposable={value:23,[Symbol.asyncDispose]:undefined,};stack.use(disposable);};assert.throws(TypeError,()=>TestBad1(),'test Bad1');\nfunction TestBad2(){let stack = new AsyncDisposableStack();const disposable={value:23,[Symbol.asyncDispose]:39,};stack.use(disposable);};assert.throws(TypeError,()=>TestBad2(),'test Bad2');" = some true := by kernel_rfl
example : inspect false "(function TestMove(){let stack = new AsyncDisposableStack();const firstDisposable={value:8,[Symbol.asyncDispose](){return 45;}};const secondDisposable={value:4,[Symbol.asyncDispose](){return 41;}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();assert.notSameValue(stack,newStack);})();" = some true := by kernel_rfl
example : inspect false "(function TestDone(){let stack = new DisposableStack();const disposable={value:7,[Symbol.dispose](){return 44;}};stack.use(disposable);stack.dispose();assert.sameValue(stack.disposed,true,'state Done');})();(function TestActive(){let stack = new DisposableStack();const disposable={value:7,[Symbol.dispose](){return 44;}};stack.use(disposable);assert.sameValue(stack.disposed,false,'state Active');})();" = some true := by kernel_rfl
example : inspect false "(function TestReturn(){let stack = new DisposableStack();assert.sameValue(stack.dispose(),undefined);})();" = some true := by kernel_rfl
example : inspect true "let values=[];(function TestNested(){let stack = new DisposableStack();stack.use({[Symbol.dispose](){values.push(701);stack.dispose();}});stack.dispose();})();assert.compareArray(values,[701]);" = some true := by kernel_rfl
example : inspect true "function TestAlpha(){let stack = new AsyncDisposableStack();stack.adopt(11,38);};assert.throws(TypeError,()=>TestAlpha(),'test Alpha');" = some false := by kernel_rfl
example : inspect true "(function TestDone(){let stack = new DisposableStack();const disposable={value:7,[Symbol.dispose](){return 44;}};stack.use(disposable);stack.dispose();assert.sameValue(stack.disposed,true,'state Done');})();(function TestActive(){let stack = new DisposableStack();const disposable={value:7,[Symbol.dispose](){return 44;}};stack.use(disposable);assert.sameValue(stack.disposed,false,'state Active');})();" = some false := by kernel_rfl
example : inspect true "(function TestReturn(){let stack = new DisposableStack();assert.sameValue(stack.dispose(),undefined);})();" = some false := by kernel_rfl
example : inspect true "(function TestMove(){let stack = new AsyncDisposableStack();const firstDisposable={value:8,[Symbol.asyncDispose](){return 45;}};const secondDisposable={value:4,[Symbol.asyncDispose](){return 41;}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();assert.notSameValue(stack,newStack);})();" = some false := by kernel_rfl
example : inspect false "let values=[];(function TestNested(){let stack = new DisposableStack();stack.use({[Symbol.dispose](){values.push(701);stack.dispose();}});stack.dispose();})();assert.compareArray(values,[701]);" = some false := by kernel_rfl
example : inspect true "let values=[];(function TestNested(){let stack = new DisposableStack();stack.use({[Symbol.dispose](){values.push(701);stack.dispose();}});stack.dispose();})();assert.compareArray(values,[700]);" = some false := by kernel_rfl
example : inspect false "(function TestDone(){let stack = new DisposableStack();const disposable={value:7,[Symbol.dispose](){return 44;}};stack.use(disposable);stack.dispose();assert.sameValue(stack.disposed,false,'state Done');})();(function TestActive(){let stack = new DisposableStack();const disposable={value:7,[Symbol.dispose](){return 44;}};stack.use(disposable);assert.sameValue(stack.disposed,false,'state Active');})();" = some false := by kernel_rfl
example : inspect false "(function TestDone(){let stack = new DisposableStack();const disposable={value:7,[Symbol.dispose](){return 44;}};stack.use(disposable);assert.sameValue(stack.disposed,true,'state Done');})();(function TestActive(){let stack = new DisposableStack();const disposable={value:7,[Symbol.dispose](){return 44;}};stack.use(disposable);assert.sameValue(stack.disposed,false,'state Active');})();" = some false := by kernel_rfl
example : inspect false "function TestAlpha(){let stack = new AsyncDisposableStack();stack.adopt(11,38);};assert.throws(TypeError,()=>TestBeta(),'test Alpha');" = none := by kernel_rfl
example : inspect false "function TestAlpha(){let stack = new AsyncDisposableStack();stack.adopt(11,38);};assert.throws(TypeError,()=>TestAlpha(),'test Alpha');function TestAlpha(){let stack = new AsyncDisposableStack();stack.adopt(11,38);};assert.throws(TypeError,()=>TestAlpha(),'test Alpha');" = none := by kernel_rfl
example : inspect false "function TestBeta(){let stack = new AsyncDisposableStack();stack.defer(29);};assert.throws(TypeError,()\n=>TestBeta(),'test Beta');" = none := by kernel_rfl
example : inspect false "function TestGamma(){let stack = new AsyncDisposableStack();stack.use(27);};assert.throws(ReferenceError,()=>TestGamma(),'test Gamma');" = none := by kernel_rfl
example : inspect false "function TestGamma(){let stack = new AsyncDisposableStack();stack.deferThrows(27);};assert.throws(TypeError,()=>TestGamma(),'test Gamma');" = none := by kernel_rfl
example : inspect false "function Test262Error(){let stack = new AsyncDisposableStack();stack.use(27);};assert.throws(TypeError,()=>TestGamma(),'test Gamma');" = none := by kernel_rfl
example : inspect false "function TestBad0(){let stack = new AsyncDisposableStack();const disposable={value:23,[Symbol.dispose]:null,};stack.use(disposable);};assert.throws(TypeError,()=>TestBad0(),'test Bad0');" = none := by kernel_rfl
example : inspect false "function TestBad1(){let stack = new AsyncDisposableStack();const disposable={value:23,[Symbol.asyncDispose]:true,};stack.use(disposable);};assert.throws(TypeError,()=>TestBad1(),'test Bad1');" = none := by kernel_rfl
example : inspect false "function TestBad1(){const stack = new AsyncDisposableStack();const disposable={value:23,[Symbol.asyncDispose]:undefined,};stack.use(disposable);};assert.throws(TypeError,()=>TestBad1(),'test Bad1');" = none := by kernel_rfl
example : inspect false "function TestBad2(){let stack = new AsyncDisposableStack();const disposable={value:23,[Symbol.asyncDispose]:333333,};stack.use(disposable);};assert.throws(TypeError,()=>TestBad2(),'test Bad2');" = none := by kernel_rfl
example : inspect false "(function TestDone(){let stack = new DisposableStack();const disposable={value:7,[Symbol.dispose](){return\n44;}};stack.use(disposable);stack.dispose();assert.sameValue(stack.disposed,true,'state Done');})();(function TestActive(){let stack = new DisposableStack();const disposable={value:7,[Symbol.dispose](){return 44;}};stack.use(disposable);assert.sameValue(stack.disposed,false,'state Active');})();" = none := by kernel_rfl
example : inspect false "(function TestDone(){let stack = new DisposableStack();const disposable={value:7,[Symbol.dispose](){return 44;}};stack.use(disposable);stack.dispose();assert.sameValue(stack.dispose,true,'state Done');})();(function TestActive(){let stack = new DisposableStack();const disposable={value:7,[Symbol.dispose](){return 44;}};stack.use(disposable);assert.sameValue(stack.disposed,false,'state Active');})();" = none := by kernel_rfl
example : inspect false "(function TestMove(){let stack = new AsyncDisposableStack();const firstDisposable={value:8,[Symbol.asyncDispose](){return 45;}};const secondDisposable={value:4,[Symbol.asyncDispose](){return 41;}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();assert.sameValue(stack,newStack);})();" = none := by kernel_rfl
example : inspect false "(function TestMove(){let stack = new AsyncDisposableStack();const firstDisposable={value:8,[Symbol.asyncDispose](){return 45;}};const secondDisposable={value:4,[Symbol.asyncDispose](){return 41;}};stack.use(firstDisposable);stack.use(firstDisposable);let newStack=stack.move();assert.notSameValue(stack,newStack);})();" = none := by kernel_rfl
example : inspect false "(function TestMove(){let stack = new AsyncDisposableStack();const firstDisposable={value:8,[Symbol.asyncDispose](){return 45;}};const secondDisposable={value:4,[Symbol.asyncDispose](){return 41;}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=newStack.move();assert.notSameValue(stack,newStack);})();" = none := by kernel_rfl
example : inspect false "(function TestReturn(){let stack = new DisposableStack();assert.sameValue(stack.dispose(),null);})();" = none := by kernel_rfl
example : inspect false "(function TestReturn(){let stack = new DisposableStack();assert.sameValue(stack.dispose(),undefined);})();;" = none := by kernel_rfl
example : inspect true "let values=[];(function TestNested(){let stack = new DisposableStack();stack.use({[Symbol.dispose](){values.push(701);}});stack.dispose();})();assert.compareArray(values,[701]);" = none := by kernel_rfl
example : inspect true "let values=[];(function TestNested(){let stack = new DisposableStack();stack.use({[Symbol.dispose](){values.pop(701);stack.dispose();}});stack.dispose();})();assert.compareArray(values,[701]);" = none := by kernel_rfl
example : inspect true "let values=[];(function TestNested(){let stack = new DisposableStack();stack.use({[Symbol.dispose](){values.push(701);stack.dispose();}});stack.dispose();})();assert.sameValue(values,[701]);" = none := by kernel_rfl
example : inspect true "let values=[0];(function TestNested(){let stack = new DisposableStack();stack.use({[Symbol.dispose](){values.push(701);stack.dispose();}});stack.dispose();})();assert.compareArray(values,[701]);" = none := by kernel_rfl

end JsProof.Test262.ErmLocal.Tests

#print axioms JsProof.Test262.ErmLocal.lex
#print axioms JsProof.Test262.ErmLocal.tokens
#print axioms JsProof.Test262.ErmLocal.frame
#print axioms JsProof.Test262.ErmLocal.runLocal
#print axioms JsProof.Test262.ErmLocal.local_trace
#print axioms JsProof.Test262.ErmLocal.stack
#print axioms JsProof.Test262.ErmLocal.useName
#print axioms JsProof.Test262.ErmLocal.Resource
#print axioms JsProof.Test262.ErmLocal.Resource.literal
#print axioms JsProof.Test262.ErmLocal.Resource.bind
#print axioms JsProof.Test262.ErmLocal.Decode.word
#print axioms JsProof.Test262.ErmLocal.Decode.message
#print axioms JsProof.Test262.ErmLocal.Decode.boolean
#print axioms JsProof.Test262.ErmLocal.Decode.Input
#print axioms JsProof.Test262.ErmLocal.Decode.takeName
#print axioms JsProof.Test262.ErmLocal.Decode.nat
#print axioms JsProof.Test262.ErmLocal.Decode.beginStack
#print axioms JsProof.Test262.ErmLocal.Decode.member
#print axioms JsProof.Test262.ErmLocal.Decode.literal
#print axioms JsProof.Test262.ErmLocal.Decode.use
#print axioms JsProof.Test262.ErmLocal.Decode.dispose
#print axioms JsProof.Test262.ErmLocal.Decode.selfCall
#print axioms JsProof.Test262.ErmLocal.Decode.namedIife
#print axioms JsProof.Test262.ErmLocal.Decode.guardedCall
#print axioms JsProof.Test262.ErmLocal.HookData
#print axioms JsProof.Test262.ErmLocal.Attempt
#print axioms JsProof.Test262.ErmLocal.Trial
#print axioms JsProof.Test262.ErmLocal.Getter
#print axioms JsProof.Test262.ErmLocal.Program
#print axioms JsProof.Test262.ErmLocal.Decode.hookData
#print axioms JsProof.Test262.ErmLocal.Decode.invalidArg
#print axioms JsProof.Test262.ErmLocal.Decode.invalidHook
#print axioms JsProof.Test262.ErmLocal.Decode.test
#print axioms JsProof.Test262.ErmLocal.Decode.trials
#print axioms JsProof.Test262.ErmLocal.Decode.transfer
#print axioms JsProof.Test262.ErmLocal.Decode.emptyStack
#print axioms JsProof.Test262.ErmLocal.Decode.getter
#print axioms JsProof.Test262.ErmLocal.Decode.pair
#print axioms JsProof.Test262.ErmLocal.Decode.reenter
#print axioms JsProof.Test262.ErmLocal.parse
#print axioms JsProof.Test262.ErmLocal.Attempt.member
#print axioms JsProof.Test262.ErmLocal.HookData.value
#print axioms JsProof.Test262.ErmLocal.arguments
#print axioms JsProof.Test262.ErmLocal.rejectOne
#print axioms JsProof.Test262.ErmLocal.preparation_failure
#print axioms JsProof.Test262.ErmLocal.Rejected
#print axioms JsProof.Test262.ErmLocal.rejected
#print axioms JsProof.Test262.ErmLocal.rejectEach
#print axioms JsProof.Test262.ErmLocal.Rejections
#print axioms JsProof.Test262.ErmLocal.reject_each
#print axioms JsProof.Test262.ErmLocal.moveNames
#print axioms JsProof.Test262.ErmLocal.setupMove
#print axioms JsProof.Test262.ErmLocal.entry
#print axioms JsProof.Test262.ErmLocal.transfer
#print axioms JsProof.Test262.ErmLocal.Transferred
#print axioms JsProof.Test262.ErmLocal.transferred
#print axioms JsProof.Test262.ErmLocal.getterOps
#print axioms JsProof.Test262.ErmLocal.checkFlag
#print axioms JsProof.Test262.ErmLocal.Observed
#print axioms JsProof.Test262.ErmLocal.observed
#print axioms JsProof.Test262.ErmLocal.Reentry
#print axioms JsProof.Test262.ErmLocal.Reentry.entry
#print axioms JsProof.Test262.ErmLocal.Reentry.invocation
#print axioms JsProof.Test262.ErmLocal.Reentry.closed
#print axioms JsProof.Test262.ErmLocal.Reentry.pending
#print axioms JsProof.Test262.ErmLocal.prepareEntry
#print axioms JsProof.Test262.ErmLocal.forbidden
#print axioms JsProof.Test262.ErmLocal.nested
#print axioms JsProof.Test262.ErmLocal.reentered
#print axioms JsProof.Test262.ErmLocal.setup
#print axioms JsProof.Test262.ErmLocal.reenter
#print axioms JsProof.Test262.ErmLocal.captured
#print axioms JsProof.Test262.ErmLocal.Reentered
#print axioms JsProof.Test262.ErmLocal.reentry_ok
#print axioms JsProof.Test262.ErmLocal.final_values
#print axioms JsProof.Test262.ErmLocal.Program.helper
#print axioms JsProof.Test262.ErmLocal.initial
#print axioms JsProof.Test262.ErmLocal.zeroSteps
#print axioms JsProof.Test262.ErmLocal.evaluate
#print axioms JsProof.Test262.ErmLocal.Effects
#print axioms JsProof.Test262.ErmLocal.effects
#print axioms JsProof.Test262.ErmLocal.approved
#print axioms JsProof.Test262.ErmLocal.Runs
#print axioms JsProof.Test262.ErmLocal.approved_iff
#print axioms JsProof.Test262.ErmLocal.Pass
#print axioms JsProof.Test262.ErmLocal.verified
#print axioms JsProof.Test262.ErmLocal.Pass.replay
