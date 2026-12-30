import Test262ErmYield
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErmYield.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : approved ⟨⟨3,4⟩,9,[],[4,9],true⟩ = true := by kernel_rfl
example : approved ⟨⟨3,4⟩,9,[4],[4,9],true⟩ = false := by kernel_rfl
example : approved ⟨⟨3,4⟩,9,[],[9,4],true⟩ = false := by kernel_rfl
example : approved ⟨⟨3,4⟩,9,[],[4,9],false⟩ = false := by kernel_rfl

example : inspect "asyncTest(async function(){let generatorBodyValues=[];async function* gen(){await using x={value:3,[Symbol.asyncDispose](){generatorBodyValues.push(4);}};yield x;}async function TestResource(){let iter=gen();await iter.next();assert.compareArray(generatorBodyValues,[]);const completion=iter.next();generatorBodyValues.push(9);const result=await completion;assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);}await TestResource();assert.compareArray(generatorBodyValues,[4,9]);});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){let generatorBodyValues=[];async function* gen(){await using x={value:3,[Symbol.asyncDispose](){generatorBodyValues.push(4);}};yield x;}async function TestResource(){let iter=gen();await iter.next();assert.compareArray(generatorBodyValues,[4]);const completion=iter.next();generatorBodyValues.push(9);const result=await completion;assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);}await TestResource();assert.compareArray(generatorBodyValues,[4,9]);});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){let generatorBodyValues=[];async function* gen(){await using x={value:3,[Symbol.asyncDispose](){generatorBodyValues.push(4);}};yield x;}async function TestResource(){let iter=gen();await iter.next();assert.compareArray(generatorBodyValues,[]);const completion=iter.next();generatorBodyValues.push(9);const result=await completion;assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);}await TestResource();assert.compareArray(generatorBodyValues,[9,4]);});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){let generatorBodyValues=[];async function* gen(){await using x={value:3,[Symbol.asyncDispose](){generatorBodyValues.push(4);}};yield x;}async function TestResource(){let iter=gen();await iter.next();assert.compareArray(generatorBodyValues,[]);const completion=iter.next();generatorBodyValues.push(9);const result=await completion;assert.sameValue(result.value,undefined);assert.sameValue(result.done,false);}await TestResource();assert.compareArray(generatorBodyValues,[4,9]);});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){let generatorBodyValues=[];async function* gen(){await using x={value:3,[Symbol.asyncDispose](){generatorBodyValues.push(4);}};yield\nx;}async function TestResource(){let iter=gen();await iter.next();assert.compareArray(generatorBodyValues,[]);const completion=iter.next();generatorBodyValues.push(9);const result=await completion;assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);}await TestResource();assert.compareArray(generatorBodyValues,[4,9]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let generatorBodyValues=[];async function* gen(){await using x={value:3,[Symbol.asyncDispose](){generatorBodyValues.push(4);}};yield 4;}async function TestResource(){let iter=gen();await iter.next();assert.compareArray(generatorBodyValues,[]);const completion=iter.next();generatorBodyValues.push(9);const result=await completion;assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);}await TestResource();assert.compareArray(generatorBodyValues,[4,9]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let generatorBodyValues=[];async function* gen(){await using x={value:3,[Symbol.asyncDispose](){generatorBodyValues.push(4);}};yield y;}async function TestResource(){let iter=gen();await iter.next();assert.compareArray(generatorBodyValues,[]);const completion=iter.next();generatorBodyValues.push(9);const result=await completion;assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);}await TestResource();assert.compareArray(generatorBodyValues,[4,9]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let generatorBodyValues=[];async\nfunction* gen(){await using x={value:3,[Symbol.asyncDispose](){generatorBodyValues.push(4);}};yield x;}async function TestResource(){let iter=gen();await iter.next();assert.compareArray(generatorBodyValues,[]);const completion=iter.next();generatorBodyValues.push(9);const result=await completion;assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);}await TestResource();assert.compareArray(generatorBodyValues,[4,9]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let generatorBodyValues=[];async function* gen(){await using x={value:3,[Symbol.asyncDispose](){generatorBodyValues.push(4);}};yield x;}async function TestResource(){let iter=gen();await iter.next();assert.compareArray(generatorBodyValues,[]);const completion=await iter.next();generatorBodyValues.push(9);const result=await completion;assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);}await TestResource();assert.compareArray(generatorBodyValues,[4,9]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let generatorBodyValues=[];async function* gen(){await using x={value:3,[Symbol.asyncDispose](){generatorBodyValues.push(4);}};yield x;}async function TestResource(){let iter=gen();await iter.return();assert.compareArray(generatorBodyValues,[]);const completion=iter.next();generatorBodyValues.push(9);const result=await completion;assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);}await TestResource();assert.compareArray(generatorBodyValues,[4,9]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let generatorBodyValues=[];async function* gen(){await using x={value:3,[Symbol.asyncDispose](){generatorBodyValues.push(4);}};yield x;}async function TestResource(){let iter=gen();await iter.next();assert.compareArray(generatorBodyValues,[]);const completion=iter.next();generatorBodyValues.push(9);const result=await completion;assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);}await TestNext();assert.compareArray(generatorBodyValues,[4,9]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let generatorBodyValues=[];async function* gen(){using x={value:3,[Symbol.asyncDispose](){generatorBodyValues.push(4);}};yield x;}async function TestResource(){let iter=gen();await iter.next();assert.compareArray(generatorBodyValues,[]);const completion=iter.next();generatorBodyValues.push(9);const result=await completion;assert.sameValue(result.value,undefined);assert.sameValue(result.done,true);}await TestResource();assert.compareArray(generatorBodyValues,[4,9]);});" = none := by kernel_rfl

end JsProof.Test262.ErmYield.Tests

#print axioms JsProof.Test262.ErmYield.lex
#print axioms JsProof.Test262.ErmYield.Program
#print axioms JsProof.Test262.ErmYield.Generator
#print axioms JsProof.Test262.ErmYield.initial
#print axioms JsProof.Test262.ErmYield.next
#print axioms JsProof.Test262.ErmYield.issued
#print axioms JsProof.Test262.ErmYield.delivered
#print axioms JsProof.Test262.ErmYield.after
#print axioms JsProof.Test262.ErmYield.answer
#print axioms JsProof.Test262.ErmYield.Answered
#print axioms JsProof.Test262.ErmYield.answered
#print axioms JsProof.Test262.ErmYield.no_reuse
#print axioms JsProof.Test262.ErmYield.no_interleaving
#print axioms JsProof.Test262.ErmYield.receive
#print axioms JsProof.Test262.ErmYield.received
#print axioms JsProof.Test262.ErmYield.openCaller
#print axioms JsProof.Test262.ErmYield.readX
#print axioms JsProof.Test262.ErmYield.Waiting
#print axioms JsProof.Test262.ErmYield.waiting
#print axioms JsProof.Test262.ErmYield.compare
#print axioms JsProof.Test262.ErmYield.Pause
#print axioms JsProof.Test262.ErmYield.start
#print axioms JsProof.Test262.ErmYield.Paused
#print axioms JsProof.Test262.ErmYield.retained
#print axioms JsProof.Test262.ErmYield.second
#print axioms JsProof.Test262.ErmYield.Resumed
#print axioms JsProof.Test262.ErmYield.resumed
#print axioms JsProof.Test262.ErmYield.observe
#print axioms JsProof.Test262.ErmYield.Observed
#print axioms JsProof.Test262.ErmYield.observed
#print axioms JsProof.Test262.ErmYield.order
#print axioms JsProof.Test262.ErmYield.run
#print axioms JsProof.Test262.ErmYield.Execution
#print axioms JsProof.Test262.ErmYield.executed
#print axioms JsProof.Test262.ErmYield.Runs
#print axioms JsProof.Test262.ErmYield.approved
#print axioms JsProof.Test262.ErmYield.approved_iff
#print axioms JsProof.Test262.ErmYield.Decode.log
#print axioms JsProof.Test262.ErmYield.Decode.comparison
#print axioms JsProof.Test262.ErmYield.Decode.probe
#print axioms JsProof.Test262.ErmYield.Decode.generator
#print axioms JsProof.Test262.ErmYield.Decode.request
#print axioms JsProof.Test262.ErmYield.Decode.program
#print axioms JsProof.Test262.ErmYield.parse
#print axioms JsProof.Test262.ErmYield.Pass
#print axioms JsProof.Test262.ErmYield.verified
#print axioms JsProof.Test262.ErmYield.Pass.replay
