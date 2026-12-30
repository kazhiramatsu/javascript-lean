import Test262SmGeneratorJob
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.SmGeneratorJob.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved

theorem callback_failure :
    (finalState [65] [66]).table.unhandled = [2] ∧
    (finalState [65] [66]).table.lookup 2 = some (.settled (.rejected (.testError 0))) :=
  ⟨rfl,rfl⟩

example : inspect "async function* f(){return \"B\";}var AsyncGenerator=(async function *(){}).constructor;assert.sameValue(f instanceof AsyncGenerator,true);f().next().then(v=>{assert.sameValue(\"\\u0042\",v.value);});" = some true := by kernel_rfl
example : inspect "async function* f(){return \"B\";}var AsyncGenerator=(async function *(){}).constructor;assert.sameValue(f instanceof AsyncGenerator,true);f().next().then(v=>{assert.sameValue(\"\\u0043\",v.value);});" = some false := by kernel_rfl
example : inspect "async function* f(){return \"B\";}var AsyncGenerator=(async function *(){}).constructor;assert.sameValue(f instanceof AsyncGenerator,false);f().next().then(v=>{assert.sameValue(\"\\u0042\",v.value);});" = some false := by kernel_rfl
example : inspect "async \nfunction* f(){return \"B\";}var AsyncGenerator=(async function *(){}).constructor;assert.sameValue(f instanceof AsyncGenerator,true);f().next().then(v=>{assert.sameValue(\"\\u0042\",v.value);});" = none := by kernel_rfl
example : inspect "async function* f(){return\n\"B\";}var AsyncGenerator=(async function *(){}).constructor;assert.sameValue(f instanceof AsyncGenerator,true);f().next().then(v=>{assert.sameValue(\"\\u0042\",v.value);});" = none := by kernel_rfl
example : inspect "async function* f(){return \"B\";}var AsyncGenerator=(async function *(){}).constructor;assert.sameValue(f instanceof AsyncGenerator,true);f().next().then(v\n=>{assert.sameValue(\"\\u0042\",v.value);});" = none := by kernel_rfl
example : inspect "async function* f(){return \"B\";}var AsyncGenerator=(async function *(){}).constructor;assert.sameValue(f instanceof AsyncGenerator,true);f().next().then(v=>{assert.sameValue(\"\\u0042\",v.done);});" = none := by kernel_rfl
example : inspect "async function* f(){return \"B\";}var AsyncGenerator=(async function *(){}).constructor;assert.sameValue(f instanceof AsyncGenerator,true);f().next().then(v=>{assert.sameValue(\"\\u0042\",v.value);});throw 0;" = none := by kernel_rfl

end JsProof.Test262.SmGeneratorJob.Tests

#print axioms JsProof.Test262.SmGeneratorJob.declaration
#print axioms JsProof.Test262.SmGeneratorJob.literal
#print axioms JsProof.Test262.SmGeneratorJob.constructor
#print axioms JsProof.Test262.SmGeneratorJob.frame
#print axioms JsProof.Test262.SmGeneratorJob.started
#print axioms JsProof.Test262.SmGeneratorJob.iterator
#print axioms JsProof.Test262.SmGeneratorJob.slots
#print axioms JsProof.Test262.SmGeneratorJob.Ready
#print axioms JsProof.Test262.SmGeneratorJob.ready
#print axioms JsProof.Test262.SmGeneratorJob.packaged
#print axioms JsProof.Test262.SmGeneratorJob.Reads
#print axioms JsProof.Test262.SmGeneratorJob.fields
#print axioms JsProof.Test262.SmGeneratorJob.Job
#print axioms JsProof.Test262.SmGeneratorJob.Table
#print axioms JsProof.Test262.SmGeneratorJob.State
#print axioms JsProof.Test262.SmGeneratorJob.textResult
#print axioms JsProof.Test262.SmGeneratorJob.stage
#print axioms JsProof.Test262.SmGeneratorJob.request
#print axioms JsProof.Test262.SmGeneratorJob.sleeping
#print axioms JsProof.Test262.SmGeneratorJob.subscribe
#print axioms JsProof.Test262.SmGeneratorJob.before
#print axioms JsProof.Test262.SmGeneratorJob.sink
#print axioms JsProof.Test262.SmGeneratorJob.respond
#print axioms JsProof.Test262.SmGeneratorJob.observerResult
#print axioms JsProof.Test262.SmGeneratorJob.inspect
#print axioms JsProof.Test262.SmGeneratorJob.tick
#print axioms JsProof.Test262.SmGeneratorJob.deliveredValue
#print axioms JsProof.Test262.SmGeneratorJob.between
#print axioms JsProof.Test262.SmGeneratorJob.finalState
#print axioms JsProof.Test262.SmGeneratorJob.suspended
#print axioms JsProof.Test262.SmGeneratorJob.resumed
#print axioms JsProof.Test262.SmGeneratorJob.compared
#print axioms JsProof.Test262.SmGeneratorJob.unhandled
#print axioms JsProof.Test262.SmGeneratorJob.ticks
#print axioms JsProof.Test262.SmGeneratorJob.exactly_two
#print axioms JsProof.Test262.SmGeneratorJob.Program
#print axioms JsProof.Test262.SmGeneratorJob.approved
#print axioms JsProof.Test262.SmGeneratorJob.Runs
#print axioms JsProof.Test262.SmGeneratorJob.approved_iff
#print axioms JsProof.Test262.SmGeneratorJob.lex
#print axioms JsProof.Test262.SmGeneratorJob.parse
#print axioms JsProof.Test262.SmGeneratorJob.Pass
#print axioms JsProof.Test262.SmGeneratorJob.verified
#print axioms JsProof.Test262.SmGeneratorJob.Pass.replay
#print axioms JsProof.Test262.SmGeneratorJob.Tests.callback_failure
