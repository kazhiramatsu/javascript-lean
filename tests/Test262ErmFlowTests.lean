import Test262ErmFlow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErmFlow.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : approved ⟨.function true,⟨1,4⟩,⟨2,7⟩,[7,4]⟩ = true := by kernel_rfl
example : approved ⟨.function false,⟨1,4⟩,⟨2,7⟩,[7]⟩ = true := by kernel_rfl
example : approved ⟨.block false false 8,⟨1,4⟩,⟨2,7⟩,[8,7,4]⟩ = true := by kernel_rfl
example : approved ⟨.block true false 8,⟨1,4⟩,⟨2,7⟩,[8,7,4]⟩ = true := by kernel_rfl
example : approved ⟨.block false true 8,⟨1,4⟩,⟨2,7⟩,[8,7,4]⟩ = true := by kernel_rfl
example : inspect "asyncTest(async function(){let functionBodyValues=[];async function TestFixture(){await using x={value:1,[Symbol.asyncDispose](){functionBodyValues.push(4);}};await using y={value:2,[Symbol.asyncDispose](){functionBodyValues.push(7);}};}functionBodyValues=[];await TestFixture();assert.compareArray(functionBodyValues,[7,4]);});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){let functionBodyValues=[];async function TestFixture(){await using x={value:1,[Symbol.asyncDispose](){functionBodyValues.push(4);}};await using y={value:2,[Symbol.asyncDispose](){functionBodyValues.push(7);}};}TestFixture();assert.compareArray(functionBodyValues,[7]);});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){let blockValues=[];{await using x={value:1,[Symbol.asyncDispose](){blockValues.push(4);}};await using y={value:2,[Symbol.asyncDispose](){blockValues.push(7);}};blockValues.push(8);}assert.compareArray(blockValues,[8,7,4]);});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){let syncMethodValues=[];{await using x={value:1,[Symbol.dispose](){syncMethodValues.push(4);}};await using y={value:2,[Symbol.dispose](){syncMethodValues.push(7);}};syncMethodValues.push(8);}assert.compareArray(syncMethodValues,[8,7,4]);});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){let mixValues=[];{await using x={value:1,[Symbol.asyncDispose](){mixValues.push(4);}};using y={value:2,[Symbol.dispose](){mixValues.push(7);}};mixValues.push(8);}assert.compareArray(mixValues,[8,7,4]);});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){let functionBodyValues=[];async function TestFixture(){await using x={value:1,[Symbol.asyncDispose](){functionBodyValues.push(4);}};await using y={value:2,[Symbol.asyncDispose](){functionBodyValues.push(7);}};}functionBodyValues=[];await TestFixture();assert.compareArray(functionBodyValues,[7]);});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){let functionBodyValues=[];async function TestFixture(){await using x={value:1,[Symbol.asyncDispose](){functionBodyValues.push(4);}};await using y={value:2,[Symbol.asyncDispose](){functionBodyValues.push(7);}};}TestFixture();assert.compareArray(functionBodyValues,[7,4]);});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){let functionBodyValues=[];async function TestFixture(){await\nusing x={value:1,[Symbol.asyncDispose](){functionBodyValues.push(4);}};await using y={value:2,[Symbol.asyncDispose](){functionBodyValues.push(7);}};}functionBodyValues=[];await TestFixture();assert.compareArray(functionBodyValues,[7,4]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let functionBodyValues=[];async function TestFixture(){await using\nx={value:1,[Symbol.asyncDispose](){functionBodyValues.push(4);}};await using y={value:2,[Symbol.asyncDispose](){functionBodyValues.push(7);}};}functionBodyValues=[];await TestFixture();assert.compareArray(functionBodyValues,[7,4]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let functionBodyValues=[];async function TestFixture(){await using x={value:1,[Symbol.asyncDispose](){functionBodyValues.push(4);}};await using y={value:2,[Symbol.asyncDispose](){functionBodyValues.push(7);}};}functionBodyValues=[];await TestNext();assert.compareArray(functionBodyValues,[7,4]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let functionBodyValues=[];async function TestFixture(){await using x={value:1,[Symbol.asyncDispose](){stale.push(4);}};await using y={value:2,[Symbol.asyncDispose](){functionBodyValues.push(7);}};}functionBodyValues=[];await TestFixture();assert.compareArray(functionBodyValues,[7,4]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let mixValues=[];{await using x={value:1,[Symbol.asyncDispose](){mixValues.push(4);}};await using y={value:2,[Symbol.dispose](){mixValues.push(7);}};mixValues.push(8);}assert.compareArray(mixValues,[8,7,4]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let blockValues=[];{await using x={value:1,[Symbol.dispose](){blockValues.push(4);}};await using y={value:2,[Symbol.asyncDispose](){blockValues.push(7);}};blockValues.push(8);}assert.compareArray(blockValues,[8,7,4]);});" = none := by kernel_rfl

end JsProof.Test262.ErmFlow.Tests

#print axioms JsProof.Test262.ErmFlow.lex
#print axioms JsProof.Test262.ErmFlow.Form
#print axioms JsProof.Test262.ErmFlow.Program
#print axioms JsProof.Test262.ErmFlow.Form.hint
#print axioms JsProof.Test262.ErmFlow.Form.symbol
#print axioms JsProof.Test262.ErmFlow.Form.output
#print axioms JsProof.Test262.ErmFlow.Form.order
#print axioms JsProof.Test262.ErmFlow.values
#print axioms JsProof.Test262.ErmFlow.Program.full
#print axioms JsProof.Test262.ErmFlow.rebind
#print axioms JsProof.Test262.ErmFlow.reassigned
#print axioms JsProof.Test262.ErmFlow.renew
#print axioms JsProof.Test262.ErmFlow.distinct
#print axioms JsProof.Test262.ErmFlow.scope
#print axioms JsProof.Test262.ErmFlow.literal
#print axioms JsProof.Test262.ErmFlow.acquire
#print axioms JsProof.Test262.ErmFlow.Registered
#print axioms JsProof.Test262.ErmFlow.registered
#print axioms JsProof.Test262.ErmFlow.Scope
#print axioms JsProof.Test262.ErmFlow.before
#print axioms JsProof.Test262.ErmFlow.setup
#print axioms JsProof.Test262.ErmFlow.initialized
#print axioms JsProof.Test262.ErmFlow.beginAwait
#print axioms JsProof.Test262.ErmFlow.waiting
#print axioms JsProof.Test262.ErmFlow.ordinary
#print axioms JsProof.Test262.ErmFlow.synchronous
#print axioms JsProof.Test262.ErmFlow.first
#print axioms JsProof.Test262.ErmFlow.remaining
#print axioms JsProof.Test262.ErmFlow.Called
#print axioms JsProof.Test262.ErmFlow.called
#print axioms JsProof.Test262.ErmFlow.compare
#print axioms JsProof.Test262.ErmFlow.observed
#print axioms JsProof.Test262.ErmFlow.immediate
#print axioms JsProof.Test262.ErmFlow.Overlap
#print axioms JsProof.Test262.ErmFlow.overlap
#print axioms JsProof.Test262.ErmFlow.listen
#print axioms JsProof.Test262.ErmFlow.caller
#print axioms JsProof.Test262.ErmFlow.waited
#print axioms JsProof.Test262.ErmFlow.ordered
#print axioms JsProof.Test262.ErmFlow.dense
#print axioms JsProof.Test262.ErmFlow.full_contents
#print axioms JsProof.Test262.ErmFlow.follow
#print axioms JsProof.Test262.ErmFlow.Post
#print axioms JsProof.Test262.ErmFlow.run
#print axioms JsProof.Test262.ErmFlow.Execution
#print axioms JsProof.Test262.ErmFlow.executed
#print axioms JsProof.Test262.ErmFlow.Runs
#print axioms JsProof.Test262.ErmFlow.approved
#print axioms JsProof.Test262.ErmFlow.approved_iff
#print axioms JsProof.Test262.ErmFlow.delayed_final_push
#print axioms JsProof.Test262.ErmFlow.Decode.literal
#print axioms JsProof.Test262.ErmFlow.Decode.client
#print axioms JsProof.Test262.ErmFlow.Decode.block
#print axioms JsProof.Test262.ErmFlow.Decode.comparison
#print axioms JsProof.Test262.ErmFlow.Decode.program
#print axioms JsProof.Test262.ErmFlow.parse
#print axioms JsProof.Test262.ErmFlow.Pass
#print axioms JsProof.Test262.ErmFlow.verified
#print axioms JsProof.Test262.ErmFlow.Pass.replay
