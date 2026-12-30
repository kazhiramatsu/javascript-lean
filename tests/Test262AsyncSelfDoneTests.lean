import Test262AsyncSelfDone
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncSelfDone.Tests

open JsProof.Values


def inspect (mode : Bool) (s : String) := ((lex s).toOption.bind parse).map (approved mode)
example : callbackArgs (.fulfilled (.scalar .null)) = some [] := by kernel_rfl
example : callbackArgs (.rejected (.object 12)) = some [.object 12] := by kernel_rfl
example : inspect false "var realDone=$DONE;var doneCalls=0;globalThis.$DONE=function(){doneCalls++;};(async function(){assert.sameValue(undefined,asyncTest({}));assert.sameValue(undefined,asyncTest(function(){return \"no\";}));assert.sameValue(undefined,asyncTest(function(){return Promise.reject(new Test262Error(\"no\"));}));})().then(()=>{assert.sameValue(doneCalls,3,'a');}).then(realDone,realDone);" = some true := by kernel_rfl
example : inspect true "const rejectionValues=[];var realDone=$DONE;globalThis.$DONE=function(mustBeDefined){rejectionValues.push(mustBeDefined);};const someObject={};(async function(){asyncTest(function(){return Promise.reject(someObject);});})().then(()=>{asyncTest(function(){return {then(res,rej){rej(false);},};});}).then(()=>{assert.compareArray(rejectionValues,[someObject,false]);}).then(realDone,realDone);" = some true := by kernel_rfl
example : inspect false "var doneCalls=0;var realDone=$DONE;globalThis.$DONE=function(noError){doneCalls++;assert.sameValue(noError,undefined,\"d\");};(async function(){asyncTest(function(){return Promise.resolve({});});})().then(()=>{assert.sameValue(doneCalls,1,\"d\");asyncTest(function(){return {then(res,rej){res(true);},};});}).then(()=>{assert.sameValue(doneCalls,2,\"d\");}).then(realDone,realDone);" = some true := by kernel_rfl
example : inspect false "var realDone=$DONE;var doneCalls=0;globalThis.$DONE=function(){doneCalls++;};(async function(){assert.sameValue(undefined,asyncTest({}));assert.sameValue(undefined,asyncTest(function(){return \"no\";}));assert.sameValue(undefined,asyncTest(function(){return Promise.reject(new Test262Error(\"no\"));}));})().then(()=>{assert.sameValue(doneCalls,2,'a');}).then(realDone,realDone);" = some false := by kernel_rfl
example : inspect true "const rejectionValues=[];var realDone=$DONE;globalThis.$DONE=function(mustBeDefined){rejectionValues.push(mustBeDefined);};const someObject={};(async function(){asyncTest(function(){return Promise.reject(someObject);});})().then(()=>{asyncTest(function(){return {then(res,rej){rej(false);},};});}).then(()=>{assert.compareArray(rejectionValues,[{},false]);}).then(realDone,realDone);" = some false := by kernel_rfl
example : inspect false "const rejectionValues=[];var realDone=$DONE;globalThis.$DONE=function(mustBeDefined){rejectionValues.push(mustBeDefined);};const someObject={};(async function(){asyncTest(function(){return Promise.reject(someObject);});})().then(()=>{asyncTest(function(){return {then(res,rej){rej(false);},};});}).then(()=>{assert.compareArray(rejectionValues,[someObject,false]);}).then(realDone,realDone);" = some false := by kernel_rfl
example : inspect true "var realDone=$DONE;var doneCalls=0;globalThis.$DONE=function(){doneCalls++;};(async function(){assert.sameValue(undefined,asyncTest({}));assert.sameValue(undefined,asyncTest(function(){return \"no\";}));assert.sameValue(undefined,asyncTest(function(){return Promise.reject(new Test262Error(\"no\"));}));})().then(()=>{assert.sameValue(doneCalls,3,'a');}).then(realDone,realDone);" = some false := by kernel_rfl
example : inspect false "var doneCalls=0;var realDone=$DONE;globalThis.$DONE=function(noError){doneCalls++;assert.sameValue(noError,undefined,\"d\");};(async function(){asyncTest(function(){return Promise.reject({});});})().then(()=>{assert.sameValue(doneCalls,1,\"d\");asyncTest(function(){return {then(res,rej){res(true);},};});}).then(()=>{assert.sameValue(doneCalls,2,\"d\");}).then(realDone,realDone);" = some false := by kernel_rfl
example : inspect false "var doneCalls=0;var realDone=$DONE;globalThis.$DONE=function(noError){doneCalls++;assert.sameValue(noError,undefined,\"d\");};(async function(){asyncTest(function(){return Promise.resolve({});});})().then(()\n=>{assert.sameValue(doneCalls,1,\"d\");asyncTest(function(){return {then(res,rej){res(true);},};});}).then(()=>{assert.sameValue(doneCalls,2,\"d\");}).then(realDone,realDone);" = none := by kernel_rfl
example : inspect false "var realDone=$DONE;var doneCalls=0;globalThis.$DONE=function(){doneCalls\n++;};(async function(){assert.sameValue(undefined,asyncTest({}));assert.sameValue(undefined,asyncTest(function(){return \"no\";}));assert.sameValue(undefined,asyncTest(function(){return Promise.reject(new Test262Error(\"no\"));}));})().then(()=>{assert.sameValue(doneCalls,3,'a');}).then(realDone,realDone);" = none := by kernel_rfl
example : inspect true "const rejectionValues=[];var realDone=$DONE;globalThis.$DONE=function(mustBeDefined){rejectionValues.push(mustBeDefined);};const someObject={};(async function(){asyncTest(function(){return Promise.reject(someObject);});})().then(()=>{asyncTest(function(){return\n{then(res,rej){rej(false);},};});}).then(()=>{assert.compareArray(rejectionValues,[someObject,false]);}).then(realDone,realDone);" = none := by kernel_rfl
example : inspect true "const rejectionValues=[];var realDone=$DONE;globalThis.$DONE=function(mustBeDefined){rejectionValues.push(mustBeDefined);};const someObject={};(async function(){asyncTest(function(){return Promise.reject(someObject);});})().then(()=>{asyncTest(function(){return {then(res,rej){rej(false);},};});}).then(()=>{assert.compareArray(rejectionValues,[someObject,false]);}).then(realDone,fakeDone);" = none := by kernel_rfl

end JsProof.Test262.AsyncSelfDone.Tests

#print axioms JsProof.Test262.AsyncSelfDone.lex
#print axioms JsProof.Test262.AsyncSelfDone.void
#print axioms JsProof.Test262.AsyncSelfDone.encode
#print axioms JsProof.Test262.AsyncSelfDone.decode
#print axioms JsProof.Test262.AsyncSelfDone.faithful
#print axioms JsProof.Test262.AsyncSelfDone.Machine
#print axioms JsProof.Test262.AsyncSelfDone.reserve
#print axioms JsProof.Test262.AsyncSelfDone.fresh
#print axioms JsProof.Test262.AsyncSelfDone.settle
#print axioms JsProof.Test262.AsyncSelfDone.subscribe
#print axioms JsProof.Test262.AsyncSelfDone.appended
#print axioms JsProof.Test262.AsyncSelfDone.notified
#print axioms JsProof.Test262.AsyncSelfDone.Reaction
#print axioms JsProof.Test262.AsyncSelfDone.tail
#print axioms JsProof.Test262.AsyncSelfDone.drain
#print axioms JsProof.Test262.AsyncSelfDone.Fifo
#print axioms JsProof.Test262.AsyncSelfDone.drained
#print axioms JsProof.Test262.AsyncSelfDone.Fifo.consumed
#print axioms JsProof.Test262.AsyncSelfDone.clean
#print axioms JsProof.Test262.AsyncSelfDone.Completed
#print axioms JsProof.Test262.AsyncSelfDone.completed
#print axioms JsProof.Test262.AsyncSelfDone.Handler
#print axioms JsProof.Test262.AsyncSelfDone.save
#print axioms JsProof.Test262.AsyncSelfDone.replace
#print axioms JsProof.Test262.AsyncSelfDone.replaced
#print axioms JsProof.Test262.AsyncSelfDone.prepare
#print axioms JsProof.Test262.AsyncSelfDone.argument
#print axioms JsProof.Test262.AsyncSelfDone.count
#print axioms JsProof.Test262.AsyncSelfDone.handle
#print axioms JsProof.Test262.AsyncSelfDone.report
#print axioms JsProof.Test262.AsyncSelfDone.reported
#print axioms JsProof.Test262.AsyncSelfDone.recorded
#print axioms JsProof.Test262.AsyncSelfDone.counted
#print axioms JsProof.Test262.AsyncSelfDone.discarded
#print axioms JsProof.Test262.AsyncSelfDone.real
#print axioms JsProof.Test262.AsyncSelfDone.delivered
#print axioms JsProof.Test262.AsyncSelfDone.Expression
#print axioms JsProof.Test262.AsyncSelfDone.eval
#print axioms JsProof.Test262.AsyncSelfDone.Invocation
#print axioms JsProof.Test262.AsyncSelfDone.Statement
#print axioms JsProof.Test262.AsyncSelfDone.Program
#print axioms JsProof.Test262.AsyncSelfDone.Resume
#print axioms JsProof.Test262.AsyncSelfDone.Label
#print axioms JsProof.Test262.AsyncSelfDone.State
#print axioms JsProof.Test262.AsyncSelfDone.attach
#print axioms JsProof.Test262.AsyncSelfDone.callbackArgs
#print axioms JsProof.Test262.AsyncSelfDone.noArgument
#print axioms JsProof.Test262.AsyncSelfDone.identity
#print axioms JsProof.Test262.AsyncSelfDone.promise
#print axioms JsProof.Test262.AsyncSelfDone.direct
#print axioms JsProof.Test262.AsyncSelfDone.synchronous
#print axioms JsProof.Test262.AsyncSelfDone.invoke
#print axioms JsProof.Test262.AsyncSelfDone.arguments
#print axioms JsProof.Test262.AsyncSelfDone.execute
#print axioms JsProof.Test262.AsyncSelfDone.block
#print axioms JsProof.Test262.AsyncSelfDone.resume
#print axioms JsProof.Test262.AsyncSelfDone.chain
#print axioms JsProof.Test262.AsyncSelfDone.start
#print axioms JsProof.Test262.AsyncSelfDone.legalValue
#print axioms JsProof.Test262.AsyncSelfDone.attach_ready
#print axioms JsProof.Test262.AsyncSelfDone.fresh_then
#print axioms JsProof.Test262.AsyncSelfDone.later
#print axioms JsProof.Test262.AsyncSelfDone.compared
#print axioms JsProof.Test262.AsyncSelfDone.returned
#print axioms JsProof.Test262.AsyncSelfDone.calls
#print axioms JsProof.Test262.AsyncSelfDone.remaining
#print axioms JsProof.Test262.AsyncSelfDone.total
#print axioms JsProof.Test262.AsyncSelfDone.run
#print axioms JsProof.Test262.AsyncSelfDone.Execution
#print axioms JsProof.Test262.AsyncSelfDone.executed
#print axioms JsProof.Test262.AsyncSelfDone.Runs
#print axioms JsProof.Test262.AsyncSelfDone.approved
#print axioms JsProof.Test262.AsyncSelfDone.complete
#print axioms JsProof.Test262.AsyncSelfDone.approved_iff
#print axioms JsProof.Test262.AsyncSelfDone.observed
#print axioms JsProof.Test262.AsyncSelfDone.Decode.saved
#print axioms JsProof.Test262.AsyncSelfDone.Decode.counter
#print axioms JsProof.Test262.AsyncSelfDone.Decode.listener
#print axioms JsProof.Test262.AsyncSelfDone.Decode.check
#print axioms JsProof.Test262.AsyncSelfDone.Decode.increment
#print axioms JsProof.Test262.AsyncSelfDone.Decode.setup
#print axioms JsProof.Test262.AsyncSelfDone.Decode.expr
#print axioms JsProof.Test262.AsyncSelfDone.Decode.method
#print axioms JsProof.Test262.AsyncSelfDone.Decode.returned
#print axioms JsProof.Test262.AsyncSelfDone.Decode.call
#print axioms JsProof.Test262.AsyncSelfDone.Decode.elements
#print axioms JsProof.Test262.AsyncSelfDone.Decode.statement
#print axioms JsProof.Test262.AsyncSelfDone.Decode.statements
#print axioms JsProof.Test262.AsyncSelfDone.Decode.callbacks
#print axioms JsProof.Test262.AsyncSelfDone.parse
#print axioms JsProof.Test262.AsyncSelfDone.Pass
#print axioms JsProof.Test262.AsyncSelfDone.verified
#print axioms JsProof.Test262.AsyncSelfDone.Pass.replay
