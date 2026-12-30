import Test262ErmUse
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErmUse.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

example : ((lex "function TestNil(){let stack=new DisposableStack();const disposable={value:7,[Symbol.asyncDispose]:null,};stack.use(disposable);};assert.throws(TypeError,()=>TestNil(),\"case\");").toOption.bind Decode.invalid).isSome = false := by kernel_rfl
example : ((lex "function TestEarly(){let stack=new DisposableStack();stack.dispose();stack.use(stack);};assert.throws(ReferenceError,()=>TestEarly(),\"case\");").toOption.bind Decode.missing).isSome = false := by kernel_rfl
example : ((lex "function TestEarly(){let stack=new DisposableStack();stack.dispose();stack.use(disposable);};assert.throws(ReferenceError,() \n=>TestEarly(),\"case\");").toOption.bind Decode.missing).isSome = false := by kernel_rfl
example : (reference "disposable" ["disposable"] ErmSync.realm).isSome = false := by kernel_rfl
example : (around ⟨2,3,[3,2]⟩ .undef ErmSync.realm).isSome = false := by kernel_rfl
example : (logged ⟨⟨4,5⟩,[5,5]⟩ true ErmSync.realm).isSome = false := by kernel_rfl

example : inspect "let valuesWithNull=[];(function TestvaluesWithNull(){let stack=new DisposableStack();valuesWithNull.push(2);stack.use(null);valuesWithNull.push(3);})();assert.compareArray(valuesWithNull,[2,3]);\nlet valuesWithUndefined=[];(function TestvaluesWithUndefined(){let stack=new DisposableStack();valuesWithUndefined.push(2);stack.use(undefined);valuesWithUndefined.push(3);})();assert.compareArray(valuesWithUndefined,[2,3]);\nfunction TestPrimitive(){let stack=new DisposableStack();stack.use(5);};assert.throws(TypeError,()=>TestPrimitive(),\"case\");\nlet valuesNormal=[];(function TestvaluesNormal(){let stack=new DisposableStack();const disposable={value:8,[Symbol.dispose](){valuesNormal.push(6);}};stack.use(disposable);stack.dispose();})();assert.compareArray(valuesNormal,[6]);\nfunction TestNil(){let stack=new DisposableStack();const disposable={value:7,[Symbol.dispose]:null,};stack.use(disposable);};assert.throws(TypeError,()=>TestNil(),\"case\");\nfunction TestUndefined(){let stack=new DisposableStack();const disposable={value:7,[Symbol.dispose]:undefined,};stack.use(disposable);};assert.throws(TypeError,()=>TestUndefined(),\"case\");\nfunction TestNumber(){let stack=new DisposableStack();const disposable={value:7,[Symbol.dispose]:123,};stack.use(disposable);};assert.throws(TypeError,()=>TestNumber(),\"case\");\nlet valuesWithTwiceDisposal=[];(function TestvaluesWithTwiceDisposal(){let stack=new DisposableStack();const disposable={value:8,[Symbol.dispose](){valuesWithTwiceDisposal.push(6);}};stack.use(disposable);stack.dispose();stack.dispose();})();assert.compareArray(valuesWithTwiceDisposal,[6]);\nfunction TestEarly(){let stack=new DisposableStack();stack.dispose();stack.use(disposable);};assert.throws(ReferenceError,()=>TestEarly(),\"case\");\nfunction TestFresh(){{let stack=new DisposableStack();const disposable={value:6,[Symbol.dispose](){throw new Test262Error(\"callback\");}};stack.use(disposable);stack.dispose();}};assert.throws(Test262Error,()=>TestFresh(),\"monitor\");\nlet firstDisposeError=new Test262Error(\"one\");let secondDisposeError=new Test262Error(\"two\");function TestTwo(){{let stack=new DisposableStack();const firstDisposable={value:6,[Symbol.dispose](){throw firstDisposeError;}};const secondDisposable={value:6,[Symbol.dispose](){throw secondDisposeError;}};stack.use(firstDisposable);stack.use(secondDisposable);stack.dispose();}};assert.throws(SuppressedError,()=>TestTwo(),\"monitor\");function RunTestTwo(){try{TestTwo();}catch(error){assert(error instanceof SuppressedError,\"check\");assert.sameValue(error.error,firstDisposeError,\"now\");assert.sameValue(error.suppressed,secondDisposeError,\"prior\");}}RunTestTwo();" = some true := by kernel_rfl

end JsProof.Test262.ErmUse.Tests

#print axioms JsProof.Test262.ErmUse.lex
#print axioms JsProof.Test262.ErmUse.Around
#print axioms JsProof.Test262.ErmUse.Logged
#print axioms JsProof.Test262.ErmUse.Invalid
#print axioms JsProof.Test262.ErmUse.Program
#print axioms JsProof.Test262.ErmUse.enter
#print axioms JsProof.Test262.ErmUse.entered
#print axioms JsProof.Test262.ErmUse.around
#print axioms JsProof.Test262.ErmUse.Around.Passed
#print axioms JsProof.Test262.ErmUse.ignored
#print axioms JsProof.Test262.ErmUse.Logged.ops
#print axioms JsProof.Test262.ErmUse.logged
#print axioms JsProof.Test262.ErmUse.Logged.Passed
#print axioms JsProof.Test262.ErmUse.pushed
#print axioms JsProof.Test262.ErmUse.Invalid.literal
#print axioms JsProof.Test262.ErmUse.prepare
#print axioms JsProof.Test262.ErmUse.prepared
#print axioms JsProof.Test262.ErmUse.invalid
#print axioms JsProof.Test262.ErmUse.Invalid.Refused
#print axioms JsProof.Test262.ErmUse.refused
#print axioms JsProof.Test262.ErmUse.reference
#print axioms JsProof.Test262.ErmUse.BeforeCall
#print axioms JsProof.Test262.ErmUse.before_call
#print axioms JsProof.Test262.ErmUse.operations
#print axioms JsProof.Test262.ErmUse.one
#print axioms JsProof.Test262.ErmUse.One
#print axioms JsProof.Test262.ErmUse.single
#print axioms JsProof.Test262.ErmUse.run
#print axioms JsProof.Test262.ErmUse.Execution
#print axioms JsProof.Test262.ErmUse.executed
#print axioms JsProof.Test262.ErmUse.Runs
#print axioms JsProof.Test262.ErmUse.approved
#print axioms JsProof.Test262.ErmUse.approved_iff
#print axioms JsProof.Test262.ErmUse.Decode.around
#print axioms JsProof.Test262.ErmUse.Decode.logged
#print axioms JsProof.Test262.ErmUse.Decode.primitive
#print axioms JsProof.Test262.ErmUse.Decode.invalid
#print axioms JsProof.Test262.ErmUse.Decode.missing
#print axioms JsProof.Test262.ErmUse.Decode.program
#print axioms JsProof.Test262.ErmUse.parse
#print axioms JsProof.Test262.ErmUse.Pass
#print axioms JsProof.Test262.ErmUse.verified
#print axioms JsProof.Test262.ErmUse.Pass.replay
