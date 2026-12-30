import Test262ErmLoop
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErmLoop.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : approved ⟨.keys,.text [54],[.text [48],.text [49],.text [54]]⟩ = true := by kernel_rfl
example : approved ⟨.values,.index 6,[.index 0,.index 1,.index 6]⟩ = true := by kernel_rfl
example : approved ⟨.counter,.index 9,[.index 0,.index 1,.index 2,.index 9]⟩ = true := by kernel_rfl

example : inspect "asyncTest(async function(){let forInStatementValues=[];for(let i in [0,1]){await using x={value:i,[Symbol.asyncDispose](){forInStatementValues.push(this.value);}};}forInStatementValues.push(\"6\");assert.compareArray(forInStatementValues,[\"0\",\"1\",\"6\"]);});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){let forOfStatementValues=[];for(let i of [0,1]){await using x={value:i,[Symbol.asyncDispose](){forOfStatementValues.push(this.value);}};}forOfStatementValues.push(6);assert.compareArray(forOfStatementValues,[0,1,6]);});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){let forStatementValues=[];for(let i =0;i<3;i++){await using x={value:i,[Symbol.asyncDispose](){forStatementValues.push(this.value);}};}forStatementValues.push(9);assert.compareArray(forStatementValues,[0,1,2,9]);});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){let forInStatementValues=[];for(let i in [0,1]){await using x={value:i,[Symbol.asyncDispose](){forInStatementValues.push(this.value);}};}forInStatementValues.push(\"6\");assert.compareArray(forInStatementValues,[0,1,\"6\"]);});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){let forOfStatementValues=[];for(let i of [0,1]){await using x={value:i,[Symbol.asyncDispose](){forOfStatementValues.push(this.value);}};}forOfStatementValues.push(6);assert.compareArray(forOfStatementValues,[\"0\",\"1\",6]);});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){let forStatementValues=[];for(let i =0;i<3;i++){await using x={value:i,[Symbol.asyncDispose](){forStatementValues.push(this.value);}};}forStatementValues.push(9);assert.compareArray(forStatementValues,[0,2,1,9]);});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){let forInStatementValues=[];for(let i in [0,1]){await using x={value:x,[Symbol.asyncDispose](){forInStatementValues.push(this.value);}};}forInStatementValues.push(\"6\");assert.compareArray(forInStatementValues,[\"0\",\"1\",\"6\"]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let forOfStatementValues=[];for(let i of [0,1]){await using\nx={value:i,[Symbol.asyncDispose](){forOfStatementValues.push(this.value);}};}forOfStatementValues.push(6);assert.compareArray(forOfStatementValues,[0,1,6]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let forOfStatementValues=[];for(let i of [0,1]){await\nusing x={value:i,[Symbol.asyncDispose](){forOfStatementValues.push(this.value);}};}forOfStatementValues.push(6);assert.compareArray(forOfStatementValues,[0,1,6]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let forInStatementValues=[];for(let i in [0,1]){await using x={value:i,[Symbol.asyncDispose](){forInStatementValues.push(x.value);}};}forInStatementValues.push(\"6\");assert.compareArray(forInStatementValues,[\"0\",\"1\",\"6\"]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let forOfStatementValues=[];for(let i of [0,1]){await using x={value:i,[Symbol.dispose](){forOfStatementValues.push(this.value);}};}forOfStatementValues.push(6);assert.compareArray(forOfStatementValues,[0,1,6]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let forStatementValues=[];for(let i =0;i<3;i\n++){await using x={value:i,[Symbol.asyncDispose](){forStatementValues.push(this.value);}};}forStatementValues.push(9);assert.compareArray(forStatementValues,[0,1,2,9]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let forStatementValues=[];for(let i =0;i<=3;i++){await using x={value:i,[Symbol.asyncDispose](){forStatementValues.push(this.value);}};}forStatementValues.push(9);assert.compareArray(forStatementValues,[0,1,2,9]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let forInStatementValues=[];for(let i in [0,1]){await using x={value:i,[Symbol.asyncDispose](){other.push(this.value);}};}forInStatementValues.push(\"6\");assert.compareArray(forInStatementValues,[\"0\",\"1\",\"6\"]);});" = none := by kernel_rfl

end JsProof.Test262.ErmLoop.Tests

#print axioms JsProof.Test262.ErmLoop.lex
#print axioms JsProof.Test262.ErmLoop.Atom
#print axioms JsProof.Test262.ErmLoop.Atom.value
#print axioms JsProof.Test262.ErmLoop.Header
#print axioms JsProof.Test262.ErmLoop.Program
#print axioms JsProof.Test262.ErmLoop.Carry
#print axioms JsProof.Test262.ErmLoop.Heap
#print axioms JsProof.Test262.ErmLoop.store
#print axioms JsProof.Test262.ErmLoop.resume
#print axioms JsProof.Test262.ErmLoop.exact_store
#print axioms JsProof.Test262.ErmLoop.round_trip
#print axioms JsProof.Test262.ErmLoop.frame
#print axioms JsProof.Test262.ErmLoop.Bound
#print axioms JsProof.Test262.ErmLoop.bound
#print axioms JsProof.Test262.ErmLoop.literal
#print axioms JsProof.Test262.ErmLoop.method
#print axioms JsProof.Test262.ErmLoop.selected
#print axioms JsProof.Test262.ErmLoop.listen
#print axioms JsProof.Test262.ErmLoop.dispose
#print axioms JsProof.Test262.ErmLoop.Waited
#print axioms JsProof.Test262.ErmLoop.waited
#print axioms JsProof.Test262.ErmLoop.step
#print axioms JsProof.Test262.ErmLoop.iterated
#print axioms JsProof.Test262.ErmLoop.count
#print axioms JsProof.Test262.ErmLoop.counted
#print axioms JsProof.Test262.ErmLoop.update
#print axioms JsProof.Test262.ErmLoop.loop
#print axioms JsProof.Test262.ErmLoop.Counted
#print axioms JsProof.Test262.ErmLoop.progression
#print axioms JsProof.Test262.ErmLoop.input
#print axioms JsProof.Test262.ErmLoop.emit
#print axioms JsProof.Test262.ErmLoop.enumerate
#print axioms JsProof.Test262.ErmLoop.layout
#print axioms JsProof.Test262.ErmLoop.iterate
#print axioms JsProof.Test262.ErmLoop.traverse
#print axioms JsProof.Test262.ErmLoop.Traversed
#print axioms JsProof.Test262.ErmLoop.traversed
#print axioms JsProof.Test262.ErmLoop.effects
#print axioms JsProof.Test262.ErmLoop.observations
#print axioms JsProof.Test262.ErmLoop.start
#print axioms JsProof.Test262.ErmLoop.run
#print axioms JsProof.Test262.ErmLoop.Execution
#print axioms JsProof.Test262.ErmLoop.executed
#print axioms JsProof.Test262.ErmLoop.Runs
#print axioms JsProof.Test262.ErmLoop.approved
#print axioms JsProof.Test262.ErmLoop.approved_iff
#print axioms JsProof.Test262.ErmLoop.Decode.atom
#print axioms JsProof.Test262.ErmLoop.Decode.expected
#print axioms JsProof.Test262.ErmLoop.Decode.clause
#print axioms JsProof.Test262.ErmLoop.Decode.iteration
#print axioms JsProof.Test262.ErmLoop.Decode.program
#print axioms JsProof.Test262.ErmLoop.parse
#print axioms JsProof.Test262.ErmLoop.Pass
#print axioms JsProof.Test262.ErmLoop.verified
#print axioms JsProof.Test262.ErmLoop.Pass.replay
