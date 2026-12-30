import Test262ErmSync
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErmSync.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : approved (.nullish ⟨1,[1]⟩ ⟨2,[2]⟩) = true := by kernel_rfl
example : approved (.move ⟨⟨2,4⟩,⟨5,6⟩⟩ [6,4] ⟨⟨1,0⟩,⟨3,2⟩⟩) = true := by kernel_rfl

example : inspect "let withNullvalues=[];(function TestFoo(){using x=null;withNullvalues.push(5);})();assert.compareArray(withNullvalues,[5]);let withUndefinedvalues=[];(function TestFoo(){using x=undefined;withUndefinedvalues.push(7);})();assert.compareArray(withUndefinedvalues,[7]);" = some true := by kernel_rfl
example : inspect "function TestClosed(){let stack=new DisposableStack();stack.dispose();let newStack=stack.move();};assert.throws(ReferenceError,()=>TestClosed(),\"already disposed\");let valuesNormal=[];(function TestMove(){let stack=new DisposableStack();const firstDisposable={value:1,[Symbol.dispose](){valuesNormal.push(6);}};const secondDisposable={value:2,[Symbol.dispose](){valuesNormal.push(8);}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();newStack.dispose();stack.dispose();})();assert.compareArray(valuesNormal,[8,6]);(function TestDistinct(){let stack=new DisposableStack();const firstDisposable={value:1,[Symbol.dispose](){return 6;}};const secondDisposable={value:2,[Symbol.dispose](){return 8;}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();assert.notSameValue(stack,newStack);})();" = some true := by kernel_rfl
example : inspect "let withNullvalues=[];(function TestFoo(){using x=null;withNullvalues.push(5);})();assert.compareArray(withNullvalues,[9]);let withUndefinedvalues=[];(function TestFoo(){using x=undefined;withUndefinedvalues.push(7);})();assert.compareArray(withUndefinedvalues,[7]);" = some false := by kernel_rfl
example : inspect "function TestClosed(){let stack=new DisposableStack();stack.dispose();let newStack=stack.move();};assert.throws(ReferenceError,()=>TestClosed(),\"already disposed\");let valuesNormal=[];(function TestMove(){let stack=new DisposableStack();const firstDisposable={value:1,[Symbol.dispose](){valuesNormal.push(6);}};const secondDisposable={value:2,[Symbol.dispose](){valuesNormal.push(8);}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();newStack.dispose();stack.dispose();})();assert.compareArray(valuesNormal,[6,8]);(function TestDistinct(){let stack=new DisposableStack();const firstDisposable={value:1,[Symbol.dispose](){return 6;}};const secondDisposable={value:2,[Symbol.dispose](){return 8;}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();assert.notSameValue(stack,newStack);})();" = some false := by kernel_rfl
example : inspect "let withNullvalues=[];(function TestFoo(){using\nx=null;withNullvalues.push(5);})();assert.compareArray(withNullvalues,[5]);let withUndefinedvalues=[];(function TestFoo(){using x=undefined;withUndefinedvalues.push(7);})();assert.compareArray(withUndefinedvalues,[7]);" = none := by kernel_rfl
example : inspect "let withNullvalues=[];(function TestFoo(){using x=null;withNullvalues.push(5);})();assert.compareArray(withNullvalues,[5]);let withUndefinedvalues=[];(function TestFoo(){using x=null;withUndefinedvalues.push(7);})();assert.compareArray(withUndefinedvalues,[7]);" = none := by kernel_rfl
example : inspect "function TestClosed(){let stack=new DisposableStack();stack.dispose();let newStack=stack.move();};assert.throws(ReferenceError,()=>TestUnknown(),\"already disposed\");let valuesNormal=[];(function TestMove(){let stack=new DisposableStack();const firstDisposable={value:1,[Symbol.dispose](){valuesNormal.push(6);}};const secondDisposable={value:2,[Symbol.dispose](){valuesNormal.push(8);}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();newStack.dispose();stack.dispose();})();assert.compareArray(valuesNormal,[8,6]);(function TestDistinct(){let stack=new DisposableStack();const firstDisposable={value:1,[Symbol.dispose](){return 6;}};const secondDisposable={value:2,[Symbol.dispose](){return 8;}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();assert.notSameValue(stack,newStack);})();" = none := by kernel_rfl
example : inspect "function TestClosed(){let stack=new DisposableStack();stack.dispose();stack.move();};assert.throws(ReferenceError,()=>TestClosed(),\"already disposed\");let valuesNormal=[];(function TestMove(){let stack=new DisposableStack();const firstDisposable={value:1,[Symbol.dispose](){valuesNormal.push(6);}};const secondDisposable={value:2,[Symbol.dispose](){valuesNormal.push(8);}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();newStack.dispose();stack.dispose();})();assert.compareArray(valuesNormal,[8,6]);(function TestDistinct(){let stack=new DisposableStack();const firstDisposable={value:1,[Symbol.dispose](){return 6;}};const secondDisposable={value:2,[Symbol.dispose](){return 8;}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();assert.notSameValue(stack,newStack);})();" = none := by kernel_rfl
example : inspect "function TestClosed(){let stack=new DisposableStack();stack.dispose();let newStack=stack.move();};assert.throws(ReferenceError,()=>TestClosed(),\"already disposed\");let valuesNormal=[];(function TestMove(){let stack=new DisposableStack();const firstDisposable={value:1,[Symbol.dispose](){valuesNormal.push(6);}};const secondDisposable={value:2,[Symbol.dispose](){valuesNormal.push(8);}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();newStack.dispose();stack.dispose();})();assert.compareArray(valuesNormal,[8,6]);(function TestDistinct(){let stack=new DisposableStack();const firstDisposable={value:1,[Symbol.dispose](){return\n6;}};const secondDisposable={value:2,[Symbol.dispose](){return 8;}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();assert.notSameValue(stack,newStack);})();" = none := by kernel_rfl
example : inspect "function TestClosed(){let stack=new DisposableStack();stack.dispose();let newStack=stack.move();};assert.throws(ReferenceError,()=>TestClosed(),\"already disposed\");let valuesNormal=[];(function TestMove(){let stack=new DisposableStack();const firstDisposable={value:1,[Symbol.dispose](){valuesNormal.push(6);}};const secondDisposable={value:2,[Symbol.dispose](){valuesNormal.push(8);}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();stack.dispose();stack.dispose();})();assert.compareArray(valuesNormal,[8,6]);(function TestDistinct(){let stack=new DisposableStack();const firstDisposable={value:1,[Symbol.dispose](){return 6;}};const secondDisposable={value:2,[Symbol.dispose](){return 8;}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();assert.notSameValue(stack,newStack);})();" = none := by kernel_rfl
example : inspect "function TestClosed(){let stack=new DisposableStack();stack.dispose();let newStack=stack.move();};assert.throws(ReferenceError,()=>TestClosed(),\"already disposed\");let valuesNormal=[];(function TestMove(){let stack=new DisposableStack();const firstDisposable={value:1,[Symbol.dispose](){valuesNormal.push(6);}};const secondDisposable={value:2,[Symbol.dispose](){valuesNormal.push(8);}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();newStack.dispose();stack.dispose();})();assert.compareArray(valuesNormal,[8,6]);(function TestDistinct(){let stack=new DisposableStack();const firstDisposable={value:1,[Symbol.dispose](){return 6;}};const secondDisposable={value:2,[Symbol.dispose](){return 8;}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();assert.notSameValue(stack,stack);})();" = none := by kernel_rfl
example : inspect "function TestClosed(){let stack=new DisposableStack();stack.dispose();let newStack=stack.move();};assert.throws(ReferenceError,()=>TestClosed(),\"already disposed\");let valuesNormal=[];(function TestMove(){let stack=new DisposableStack();const firstDisposable={value:1,[Symbol.asyncDispose](){valuesNormal.push(6);}};const secondDisposable={value:2,[Symbol.dispose](){valuesNormal.push(8);}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();newStack.dispose();stack.dispose();})();assert.compareArray(valuesNormal,[8,6]);(function TestDistinct(){let stack=new DisposableStack();const firstDisposable={value:1,[Symbol.dispose](){return 6;}};const secondDisposable={value:2,[Symbol.dispose](){return 8;}};stack.use(firstDisposable);stack.use(secondDisposable);let newStack=stack.move();assert.notSameValue(stack,newStack);})();" = none := by kernel_rfl

end JsProof.Test262.ErmSync.Tests

#print axioms JsProof.Test262.ErmSync.lex
#print axioms JsProof.Test262.ErmSync.Check
#print axioms JsProof.Test262.ErmSync.Pair
#print axioms JsProof.Test262.ErmSync.Program
#print axioms JsProof.Test262.ErmSync.realm
#print axioms JsProof.Test262.ErmSync.log
#print axioms JsProof.Test262.ErmSync.compare
#print axioms JsProof.Test262.ErmSync.compared
#print axioms JsProof.Test262.ErmSync.Nullish
#print axioms JsProof.Test262.ErmSync.optional
#print axioms JsProof.Test262.ErmSync.skip
#print axioms JsProof.Test262.ErmSync.Skipped
#print axioms JsProof.Test262.ErmSync.skipped
#print axioms JsProof.Test262.ErmSync.pending
#print axioms JsProof.Test262.ErmSync.refused
#print axioms JsProof.Test262.ErmSync.item
#print axioms JsProof.Test262.ErmSync.names
#print axioms JsProof.Test262.ErmSync.setup
#print axioms JsProof.Test262.ErmSync.entry
#print axioms JsProof.Test262.ErmSync.transfer
#print axioms JsProof.Test262.ErmSync.Transferred
#print axioms JsProof.Test262.ErmSync.transferred
#print axioms JsProof.Test262.ErmSync.dispose
#print axioms JsProof.Test262.ErmSync.run
#print axioms JsProof.Test262.ErmSync.Execution
#print axioms JsProof.Test262.ErmSync.executed
#print axioms JsProof.Test262.ErmSync.Runs
#print axioms JsProof.Test262.ErmSync.approved
#print axioms JsProof.Test262.ErmSync.approved_iff
#print axioms JsProof.Test262.ErmSync.Decode.beginLog
#print axioms JsProof.Test262.ErmSync.Decode.nilCase
#print axioms JsProof.Test262.ErmSync.Decode.nullish
#print axioms JsProof.Test262.ErmSync.Decode.move
#print axioms JsProof.Test262.ErmSync.Decode.closed
#print axioms JsProof.Test262.ErmSync.Decode.method
#print axioms JsProof.Test262.ErmSync.Decode.transferring
#print axioms JsProof.Test262.ErmSync.Decode.transfer
#print axioms JsProof.Test262.ErmSync.Decode.start
#print axioms JsProof.Test262.ErmSync.parse
#print axioms JsProof.Test262.ErmSync.Pass
#print axioms JsProof.Test262.ErmSync.verified
#print axioms JsProof.Test262.ErmSync.Pass.replay
