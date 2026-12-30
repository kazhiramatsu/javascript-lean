import Test262ErmDiscard
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.ErmDiscard.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : approved ⟨6,8,[6,8]⟩ = true := by kernel_rfl
example : approved ⟨6,8,[8,6]⟩ = false := by kernel_rfl
example : approved ⟨6,8,[6]⟩ = false := by kernel_rfl

example : inspect "asyncTest(async function(){let values=[];async function TestDiscard(){let stack=new AsyncDisposableStack();const neverResolves=Promise.withResolvers().promise;stack.use({[Symbol.dispose](){return neverResolves}});await stack.disposeAsync();values.push(6);await using x={[Symbol.dispose]:()=>neverResolves};values.push(8);};await TestDiscard();assert.compareArray(values,[6,8]);});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){let values=[];async function TestDiscard(){let stack=new AsyncDisposableStack();const neverResolves=Promise.withResolvers().promise;stack.use({[Symbol.dispose](){return neverResolves;}});await stack.disposeAsync();values.push(6);await using x={[Symbol.dispose]:()=>neverResolves};values.push(8);};await TestDiscard();assert.compareArray(values,[6,8]);});" = some true := by kernel_rfl
example : inspect "asyncTest(async function(){let values=[];async function TestDiscard(){let stack=new AsyncDisposableStack();const neverResolves=Promise.withResolvers().promise;stack.use({[Symbol.dispose](){return neverResolves}});await stack.disposeAsync();values.push(6);await using x={[Symbol.dispose]:()=>neverResolves};values.push(8);};await TestDiscard();assert.compareArray(values,[8,6]);});" = some false := by kernel_rfl
example : inspect "asyncTest(async function(){let values=[];async function TestDiscard(){let stack=new AsyncDisposableStack();const neverResolves=Promise.withResolvers().promise;stack.use({[Symbol.dispose](){return\nneverResolves}});await stack.disposeAsync();values.push(6);await using x={[Symbol.dispose]:()=>neverResolves};values.push(8);};await TestDiscard();assert.compareArray(values,[6,8]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let values=[];async function TestDiscard(){let stack=new AsyncDisposableStack();const neverResolves=Promise.withResolvers().promise;stack.use({[Symbol.dispose](){return undefined}});await stack.disposeAsync();values.push(6);await using x={[Symbol.dispose]:()=>neverResolves};values.push(8);};await TestDiscard();assert.compareArray(values,[6,8]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let values=[];async function TestDiscard(){let stack=new AsyncDisposableStack();const neverResolves=Promise.withResolvers().promise;stack.use({[Symbol.dispose](){return neverResolves}});await stack.disposeAsync();values.push(6);await using x={[Symbol.dispose]:()\n=>neverResolves};values.push(8);};await TestDiscard();assert.compareArray(values,[6,8]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let values=[];async function TestDiscard(){let stack=new AsyncDisposableStack();const neverResolves=Promise.withResolvers().promise;stack.use({[Symbol.dispose](){return neverResolves}});await stack.disposeAsync();values.push(6);await using x={[Symbol.dispose]:()=>x};values.push(8);};await TestDiscard();assert.compareArray(values,[6,8]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let values=[];async function TestDiscard(){let stack=new AsyncDisposableStack();const neverResolves=Promise.withResolvers().promise;stack.use({[Symbol.dispose](){return neverResolves}});await stack.disposeAsync();values.push(6);await\nusing x={[Symbol.dispose]:()=>neverResolves};values.push(8);};await TestDiscard();assert.compareArray(values,[6,8]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let values=[];async function TestDiscard(){let stack=new AsyncDisposableStack();const neverResolves=Promise.withResolvers().promise;stack.use({[Symbol.asyncDispose](){return neverResolves}});await stack.disposeAsync();values.push(6);await using x={[Symbol.dispose]:()=>neverResolves};values.push(8);};await TestDiscard();assert.compareArray(values,[6,8]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let values=[];async function TestDiscard(){let stack=new AsyncDisposableStack();const neverResolves=Promise.withResolvers().promise;stack.use({[Symbol.dispose](){return neverResolves}});stack.disposeAsync();values.push(6);await using x={[Symbol.dispose]:()=>neverResolves};values.push(8);};await TestDiscard();assert.compareArray(values,[6,8]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let values=[];async function TestDiscard(){let stack=new AsyncDisposableStack();const neverResolves=Promise.withResolvers().resolve;stack.use({[Symbol.dispose](){return neverResolves}});await stack.disposeAsync();values.push(6);await using x={[Symbol.dispose]:()=>neverResolves};values.push(8);};await TestDiscard();assert.compareArray(values,[6,8]);});" = none := by kernel_rfl
example : inspect "asyncTest(async function(){let values=[];async function TestDiscard(){let stack=new AsyncDisposableStack();const neverResolves=Promise.withResolvers().promise;stack.use({[Symbol.dispose](){return neverResolves}});await stack.disposeAsync();values.push(6);await using x={[Symbol.dispose]:()=>neverResolves};values.push(8);};await TestOther();assert.compareArray(values,[6,8]);});" = none := by kernel_rfl

end JsProof.Test262.ErmDiscard.Tests

#print axioms JsProof.Test262.ErmDiscard.lex
#print axioms JsProof.Test262.ErmDiscard.Program
#print axioms JsProof.Test262.ErmDiscard.Pending
#print axioms JsProof.Test262.ErmDiscard.install
#print axioms JsProof.Test262.ErmDiscard.setup
#print axioms JsProof.Test262.ErmDiscard.Capability
#print axioms JsProof.Test262.ErmDiscard.Capability.object
#print axioms JsProof.Test262.ErmDiscard.capability
#print axioms JsProof.Test262.ErmDiscard.Created
#print axioms JsProof.Test262.ErmDiscard.bind
#print axioms JsProof.Test262.ErmDiscard.Bound
#print axioms JsProof.Test262.ErmDiscard.bound
#print axioms JsProof.Test262.ErmDiscard.result
#print axioms JsProof.Test262.ErmDiscard.literal
#print axioms JsProof.Test262.ErmDiscard.inspect
#print axioms JsProof.Test262.ErmDiscard.inspected
#print axioms JsProof.Test262.ErmDiscard.discard
#print axioms JsProof.Test262.ErmDiscard.close
#print axioms JsProof.Test262.ErmDiscard.Closed
#print axioms JsProof.Test262.ErmDiscard.closed
#print axioms JsProof.Test262.ErmDiscard.use
#print axioms JsProof.Test262.ErmDiscard.openStack
#print axioms JsProof.Test262.ErmDiscard.prepared
#print axioms JsProof.Test262.ErmDiscard.prepared_iff
#print axioms JsProof.Test262.ErmDiscard.release
#print axioms JsProof.Test262.ErmDiscard.Released
#print axioms JsProof.Test262.ErmDiscard.released
#print axioms JsProof.Test262.ErmDiscard.lexical
#print axioms JsProof.Test262.ErmDiscard.Lexical
#print axioms JsProof.Test262.ErmDiscard.lexical_exit
#print axioms JsProof.Test262.ErmDiscard.order
#print axioms JsProof.Test262.ErmDiscard.run
#print axioms JsProof.Test262.ErmDiscard.Execution
#print axioms JsProof.Test262.ErmDiscard.executed
#print axioms JsProof.Test262.ErmDiscard.Runs
#print axioms JsProof.Test262.ErmDiscard.approved
#print axioms JsProof.Test262.ErmDiscard.approved_iff
#print axioms JsProof.Test262.ErmDiscard.completed_without_settling
#print axioms JsProof.Test262.ErmDiscard.Decode.stack
#print axioms JsProof.Test262.ErmDiscard.Decode.lexical
#print axioms JsProof.Test262.ErmDiscard.Decode.program
#print axioms JsProof.Test262.ErmDiscard.parse
#print axioms JsProof.Test262.ErmDiscard.Pass
#print axioms JsProof.Test262.ErmDiscard.verified
#print axioms JsProof.Test262.ErmDiscard.Pass.replay
