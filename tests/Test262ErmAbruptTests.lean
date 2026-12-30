import Test262ErmAbrupt
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErmAbrupt.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : Delay.once.order 34 = [.dispose 2,.adopt 6 1,.forward 4 5,.checkType 34 6,.forward 1 7,.complete 0] := by kernel_rfl
example : Delay.now.order 20 = [.forward 3 4,.adopt 5 1,.checkType 20 5,.forward 1 6,.complete 0] := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,async [Symbol.asyncDispose](){await 0;throw new Test262Error('boom');}};};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,[Symbol.asyncDispose](){throw new Test262Error('boom');}};};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,[Symbol.asyncDispose](){throw new Test262Error('boom');}};using y={value:4,[Symbol.dispose](){return 7;}};};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,[Symbol.asyncDispose](){return 7;}};using y={value:4,[Symbol.dispose](){throw new Test262Error('boom');}};};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,[Symbol.dispose](){throw new Test262Error('boom');}};}await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,[Symbol.asyncDispose](){return 7;}};throw new Test262Error('boom');};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){throw new Test262Error('boom');await using x={value:2,[Symbol.asyncDispose](){return 7;}};};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected')});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){let values=[];async function TestBroken(){await using x={value:5};values.push(31);};await assert.throwsAsync(TypeError,()=>TestBroken(),'rejected');});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,async [Symbol.asyncDispose](){await 1;throw new Test262Error('boom');}};};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,async\n[Symbol.asyncDispose](){await 0;throw new Test262Error('boom');}};};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await\nusing x={value:2,async [Symbol.asyncDispose](){await 0;throw new Test262Error('boom');}};};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using\nx={value:2,[Symbol.asyncDispose](){throw new Test262Error('boom');}};};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,[Symbol.asyncDispose](){throw\nnew Test262Error('boom');}};};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,[Symbol.asyncDispose](){throw new Test262Error('boom');}};};await assert.throwsAsync(TypeError,()=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,[Other.asyncDispose](){throw new Test262Error('boom');}};};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,[Symbol.asyncDispose](){throw new Test262Error('boom');}};using x={value:4,[Symbol.dispose](){return 7;}};};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,[Symbol.asyncDispose](){throw new Test262Error('boom');}};await using y={value:4,[Symbol.dispose](){return 7;}};};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,[Symbol.asyncDispose](){throw new Test262Error('boom');}};using y={value:4,[Symbol.dispose](){return\n7;}};};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,[Symbol.asyncDispose](){return 7;}};using\ny={value:4,[Symbol.dispose](){throw new Test262Error('boom');}};};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,[Symbol.asyncDispose](){return 7;}};using y={value:4,[Symbol.asyncDispose](){throw new Test262Error('boom');}};};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,[Symbol.other](){throw new Test262Error('boom');}};}await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,[Symbol.dispose](){throw new Test262Error('boom');}};}await assert.throws(Test262Error,()=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,[Symbol.dispose](){throw new Test262Error('boom');}};}await assert.throwsAsync(Test262Error,()\n=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,[Symbol.dispose](){throw new Test262Error('boom');}};}assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,[Symbol.asyncDispose](){return 7;}};throw\nnew Test262Error('boom');};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,[Symbol.asyncDispose](){return;}};throw new Test262Error('boom');};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){return new Test262Error('boom');await using x={value:2,[Symbol.asyncDispose](){return 7;}};};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected')});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){throw new Test262Error('boom');await using x={value:2,[Symbol.asyncDispose](){return\n7;}};};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected')});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){throw new Test262Error('boom');await\nusing x={value:2,[Symbol.asyncDispose](){return 7;}};};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected')});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let values=[];async function TestBroken(){await using x={value:5};values.push(31);};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let values=[];async function TestBroken(){await using x={value:5};other.push(31);};await assert.throwsAsync(TypeError,()=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let values=[];async function TestBroken(){await using x={get value(){}};values.push(31);};await assert.throwsAsync(TypeError,()=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let values=[];async function TestBroken(){await using x={value:5,[Symbol.asyncDispose](){}};values.push(31);};await assert.throwsAsync(TypeError,()=>TestBroken(),'rejected');});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){await using x={value:2,[Symbol.asyncDispose](){throw new Test262Error('boom');}};};await assert.throwsAsync(Test262Error,()=>TestBroken(),'rejected');});;extra();" = none := by kernel_rfl
example : inspect "asyncTest(async function(){async function TestBroken(){throw new Test262Error('boom');await using x={value:2,[Symbol.asyncDispose](){return 7;}};};await assert.throwsAsync(Test262Error,()=>TestOther(),'rejected')});" = none := by kernel_rfl

end JsProof.Test262.ErmAbrupt.Tests

#print axioms JsProof.Test262.ErmAbrupt.lex
#print axioms JsProof.Test262.ErmAbrupt.Body
#print axioms JsProof.Test262.ErmAbrupt.Body.code
#print axioms JsProof.Test262.ErmAbrupt.Decl
#print axioms JsProof.Test262.ErmAbrupt.Decl.literal
#print axioms JsProof.Test262.ErmAbrupt.Entry
#print axioms JsProof.Test262.ErmAbrupt.bind
#print axioms JsProof.Test262.ErmAbrupt.Bound
#print axioms JsProof.Test262.ErmAbrupt.bound
#print axioms JsProof.Test262.ErmAbrupt.noMethod
#print axioms JsProof.Test262.ErmAbrupt.missing
#print axioms JsProof.Test262.ErmAbrupt.capturedCode
#print axioms JsProof.Test262.ErmAbrupt.invoke
#print axioms JsProof.Test262.ErmAbrupt.inline
#print axioms JsProof.Test262.ErmAbrupt.Block
#print axioms JsProof.Test262.ErmAbrupt.Delay
#print axioms JsProof.Test262.ErmAbrupt.Suspension
#print axioms JsProof.Test262.ErmAbrupt.Wave
#print axioms JsProof.Test262.ErmAbrupt.Wave.delay
#print axioms JsProof.Test262.ErmAbrupt.refuse
#print axioms JsProof.Test262.ErmAbrupt.pause
#print axioms JsProof.Test262.ErmAbrupt.later
#print axioms JsProof.Test262.ErmAbrupt.startCall
#print axioms JsProof.Test262.ErmAbrupt.Body.delayed
#print axioms JsProof.Test262.ErmAbrupt.unwind
#print axioms JsProof.Test262.ErmAbrupt.launch
#print axioms JsProof.Test262.ErmAbrupt.awakened
#print axioms JsProof.Test262.ErmAbrupt.resume
#print axioms JsProof.Test262.ErmAbrupt.finish
#print axioms JsProof.Test262.ErmAbrupt.Unwinds
#print axioms JsProof.Test262.ErmAbrupt.unwind_sound
#print axioms JsProof.Test262.ErmAbrupt.paused
#print axioms JsProof.Test262.ErmAbrupt.resumed
#print axioms JsProof.Test262.ErmAbrupt.awakened_error
#print axioms JsProof.Test262.ErmAbrupt.interleaved
#print axioms JsProof.Test262.ErmAbrupt.Delay.bridge
#print axioms JsProof.Test262.ErmAbrupt.Delay.order
#print axioms JsProof.Test262.ErmAbrupt.three
#print axioms JsProof.Test262.ErmAbrupt.continueJobs
#print axioms JsProof.Test262.ErmAbrupt.receipt
#print axioms JsProof.Test262.ErmAbrupt.Checked
#print axioms JsProof.Test262.ErmAbrupt.handle
#print axioms JsProof.Test262.ErmAbrupt.Handled
#print axioms JsProof.Test262.ErmAbrupt.handled
#print axioms JsProof.Test262.ErmAbrupt.delayed_jobs
#print axioms JsProof.Test262.ErmAbrupt.Clean
#print axioms JsProof.Test262.ErmAbrupt.done
#print axioms JsProof.Test262.ErmAbrupt.completed
#print axioms JsProof.Test262.ErmAbrupt.Kind
#print axioms JsProof.Test262.ErmAbrupt.Program
#print axioms JsProof.Test262.ErmAbrupt.Program.ctor
#print axioms JsProof.Test262.ErmAbrupt.Program.target
#print axioms JsProof.Test262.ErmAbrupt.Program.delay
#print axioms JsProof.Test262.ErmAbrupt.Program.message
#print axioms JsProof.Test262.ErmAbrupt.Program.starts
#print axioms JsProof.Test262.ErmAbrupt.method
#print axioms JsProof.Test262.ErmAbrupt.Program.locals
#print axioms JsProof.Test262.ErmAbrupt.prepared
#print axioms JsProof.Test262.ErmAbrupt.not_reached
#print axioms JsProof.Test262.ErmAbrupt.no_push
#print axioms JsProof.Test262.ErmAbrupt.in_reverse
#print axioms JsProof.Test262.ErmAbrupt.scalar
#print axioms JsProof.Test262.ErmAbrupt.Extra
#print axioms JsProof.Test262.ErmAbrupt.inspect
#print axioms JsProof.Test262.ErmAbrupt.run
#print axioms JsProof.Test262.ErmAbrupt.Execution
#print axioms JsProof.Test262.ErmAbrupt.executed
#print axioms JsProof.Test262.ErmAbrupt.Runs
#print axioms JsProof.Test262.ErmAbrupt.approved
#print axioms JsProof.Test262.ErmAbrupt.approved_iff
#print axioms JsProof.Test262.ErmAbrupt.Decode.binding
#print axioms JsProof.Test262.ErmAbrupt.Decode.header
#print axioms JsProof.Test262.ErmAbrupt.Decode.raising
#print axioms JsProof.Test262.ErmAbrupt.Decode.returning
#print axioms JsProof.Test262.ErmAbrupt.Decode.returningX
#print axioms JsProof.Test262.ErmAbrupt.Decode.second
#print axioms JsProof.Test262.ErmAbrupt.Decode.ordinary
#print axioms JsProof.Test262.ErmAbrupt.Decode.normal
#print axioms JsProof.Test262.ErmAbrupt.Decode.body
#print axioms JsProof.Test262.ErmAbrupt.Decode.optionalSemi
#print axioms JsProof.Test262.ErmAbrupt.Decode.assertion
#print axioms JsProof.Test262.ErmAbrupt.Decode.program
#print axioms JsProof.Test262.ErmAbrupt.parse
#print axioms JsProof.Test262.ErmAbrupt.Pass
#print axioms JsProof.Test262.ErmAbrupt.verified
#print axioms JsProof.Test262.ErmAbrupt.Pass.replay
