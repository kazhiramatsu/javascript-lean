import Test262AsyncSelf
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncSelf.Tests

open JsProof.Values


def inspect (s : String) := ((lex s).toOption.bind parse).map approved
example : thenFault .undef initial = some (.notCoercible,initial) := by kernel_rfl
example : thenFault (.object 27) initial = some (.notCallable,initial) := by kernel_rfl
example : thenFault (.object 39) initial = none := by kernel_rfl
example : testInstance initial (.object 2) (.object 15) = some false := by kernel_rfl
example : testInstance initial (.object 4) (.object 15) = some true := by kernel_rfl
example : inspect "var called=false;var msg='local';function $DONE(error){called=true;assert(error instanceof Test262Error);assert.sameValue(error.message,msg,'payload');}asyncTest(function(){throw new Test262Error(msg);});assert(called,'done');" = some true := by kernel_rfl
example : inspect "const doneValues=[];function $DONE(error){doneValues.push(error instanceof Test262Error);}asyncTest({});\nasyncTest('text');assert.compareArray(doneValues,[true,true]);" = some true := by kernel_rfl
example : inspect "const doneValues=[];function $DONE(error){doneValues.push(error instanceof TypeError);}asyncTest(function(){return {};});\nasyncTest(function(){return 'text';});assert.compareArray(doneValues,[true,true]);" = some true := by kernel_rfl
example : inspect "function makePromise(){return {then(res,rej){throw new Error('unreachable');},};}assert(!Object.hasOwn(globalThis,'$DONE'),'flag');assert.throws(Test262Error,function(){asyncTest(makePromise);});" = some true := by kernel_rfl
example : inspect "var called=false;var msg='local';function $DONE(error){called=true;assert(error instanceof Test262Error);assert.sameValue(error.message,msg,'payload');}asyncTest(function(){throw\nnew Test262Error(msg);});assert(called,'done');" = none := by kernel_rfl
example : inspect "function makePromise(){return\n{then(res,rej){throw new Error('unreachable');},};}assert(!Object.hasOwn(globalThis,'$DONE'),'flag');assert.throws(Test262Error,function(){asyncTest(makePromise);});" = none := by kernel_rfl
example : inspect "const doneValues=[];function $DONE(error){doneValues.push(error instanceof TypeError);}asyncTest({});\nasyncTest('text');assert.compareArray(doneValues,[true,true]);" = some false := by kernel_rfl
example : inspect "const doneValues=[];function $DONE(error){doneValues.push(error instanceof TypeError);}asyncTest(function(){return {};});\nasyncTest(function(){return 'text';});assert.compareArray(doneValues,[true,false]);" = some false := by kernel_rfl
example : inspect "const doneValues=[];function $DONE(error){doneValues.push(error instanceof TypeError);}asyncTest(function(){return\n{};});\nasyncTest(function(){return 'text';});assert.compareArray(doneValues,[true,true]);" = none := by kernel_rfl
example : inspect "const doneValues=[];function $DONE(error){doneValues.push(bad instanceof Test262Error);}asyncTest({});\nasyncTest('text');assert.compareArray(doneValues,[true,true]);" = none := by kernel_rfl
example : inspect "const doneValues=[];function done(error){doneValues.push(error instanceof Test262Error);}asyncTest({});\nasyncTest('text');assert.compareArray(doneValues,[true,true]);" = none := by kernel_rfl
example : inspect "function makePromise(){return {then(res,rej){throw new Error('unreachable');},};}assert(!Object.has(globalThis,'$DONE'),'flag');assert.throws(Test262Error,function(){asyncTest(makePromise);});" = none := by kernel_rfl
example : inspect "var called=false;var msg='local';function $DONE(error){called=true;assert(error instanceof Test262Error);assert.sameValue(error.message,msg,'payload');}asyncTest(function(){throw new Test262Error(msg);});assert(called,'done');x" = none := by kernel_rfl

end JsProof.Test262.AsyncSelf.Tests

#print axioms JsProof.Test262.AsyncSelf.lex
#print axioms JsProof.Test262.AsyncSelf.method
#print axioms JsProof.Test262.AsyncSelf.initial
#print axioms JsProof.Test262.AsyncSelf.array_push
#print axioms JsProof.Test262.AsyncSelf.intrinsic
#print axioms JsProof.Test262.AsyncSelf.withDone
#print axioms JsProof.Test262.AsyncSelf.absent
#print axioms JsProof.Test262.AsyncSelf.no_flag
#print axioms JsProof.Test262.AsyncSelf.makeError
#print axioms JsProof.Test262.AsyncSelf.typeFailure
#print axioms JsProof.Test262.AsyncSelf.failure
#print axioms JsProof.Test262.AsyncSelf.instanceOps
#print axioms JsProof.Test262.AsyncSelf.testInstance
#print axioms JsProof.Test262.AsyncSelf.tested
#print axioms JsProof.Test262.AsyncSelf.assertInstance
#print axioms JsProof.Test262.AsyncSelf.asserted
#print axioms JsProof.Test262.AsyncSelf.missingFlag
#print axioms JsProof.Test262.AsyncSelf.wrongInput
#print axioms JsProof.Test262.AsyncSelf.bind
#print axioms JsProof.Test262.AsyncSelf.newArray
#print axioms JsProof.Test262.AsyncSelf.prepareLog
#print axioms JsProof.Test262.AsyncSelf.projection
#print axioms JsProof.Test262.AsyncSelf.push
#print axioms JsProof.Test262.AsyncSelf.Pushed
#print axioms JsProof.Test262.AsyncSelf.pushed
#print axioms JsProof.Test262.AsyncSelf.dense
#print axioms JsProof.Test262.AsyncSelf.Dense
#print axioms JsProof.Test262.AsyncSelf.read_all
#print axioms JsProof.Test262.AsyncSelf.compare
#print axioms JsProof.Test262.AsyncSelf.Compared
#print axioms JsProof.Test262.AsyncSelf.compared
#print axioms JsProof.Test262.AsyncSelf.deliver
#print axioms JsProof.Test262.AsyncSelf.enabled
#print axioms JsProof.Test262.AsyncSelf.not_entered
#print axioms JsProof.Test262.AsyncSelf.forward
#print axioms JsProof.Test262.AsyncSelf.guarded
#print axioms JsProof.Test262.AsyncSelf.caught
#print axioms JsProof.Test262.AsyncSelf.seeThrown
#print axioms JsProof.Test262.AsyncSelf.raise
#print axioms JsProof.Test262.AsyncSelf.called
#print axioms JsProof.Test262.AsyncSelf.Called
#print axioms JsProof.Test262.AsyncSelf.observed
#print axioms JsProof.Test262.AsyncSelf.finish
#print axioms JsProof.Test262.AsyncSelf.finished
#print axioms JsProof.Test262.AsyncSelf.admitted
#print axioms JsProof.Test262.AsyncSelf.poisoned
#print axioms JsProof.Test262.AsyncSelf.without
#print axioms JsProof.Test262.AsyncSelf.Without
#print axioms JsProof.Test262.AsyncSelf.disabled
#print axioms JsProof.Test262.AsyncSelf.Value
#print axioms JsProof.Test262.AsyncSelf.value
#print axioms JsProof.Test262.AsyncSelf.Fault
#print axioms JsProof.Test262.AsyncSelf.thenFault
#print axioms JsProof.Test262.AsyncSelf.Faults
#print axioms JsProof.Test262.AsyncSelf.fault
#print axioms JsProof.Test262.AsyncSelf.badThen
#print axioms JsProof.Test262.AsyncSelf.then_error
#print axioms JsProof.Test262.AsyncSelf.report
#print axioms JsProof.Test262.AsyncSelf.reported
#print axioms JsProof.Test262.AsyncSelf.Batch
#print axioms JsProof.Test262.AsyncSelf.Program
#print axioms JsProof.Test262.AsyncSelf.reject
#print axioms JsProof.Test262.AsyncSelf.trial
#print axioms JsProof.Test262.AsyncSelf.Trial
#print axioms JsProof.Test262.AsyncSelf.tried
#print axioms JsProof.Test262.AsyncSelf.runAll
#print axioms JsProof.Test262.AsyncSelf.Trace
#print axioms JsProof.Test262.AsyncSelf.traced
#print axioms JsProof.Test262.AsyncSelf.batch
#print axioms JsProof.Test262.AsyncSelf.Batch.Passed
#print axioms JsProof.Test262.AsyncSelf.passed
#print axioms JsProof.Test262.AsyncSelf.run
#print axioms JsProof.Test262.AsyncSelf.Execution
#print axioms JsProof.Test262.AsyncSelf.executed
#print axioms JsProof.Test262.AsyncSelf.Runs
#print axioms JsProof.Test262.AsyncSelf.approved
#print axioms JsProof.Test262.AsyncSelf.complete
#print axioms JsProof.Test262.AsyncSelf.approved_iff
#print axioms JsProof.Test262.AsyncSelf.Decode.diagnostic
#print axioms JsProof.Test262.AsyncSelf.Decode.actual
#print axioms JsProof.Test262.AsyncSelf.Decode.functionBody
#print axioms JsProof.Test262.AsyncSelf.Decode.group
#print axioms JsProof.Test262.AsyncSelf.Decode.bools
#print axioms JsProof.Test262.AsyncSelf.Decode.listener
#print axioms JsProof.Test262.AsyncSelf.Decode.batch
#print axioms JsProof.Test262.AsyncSelf.Decode.immediate
#print axioms JsProof.Test262.AsyncSelf.Decode.missing
#print axioms JsProof.Test262.AsyncSelf.parse
#print axioms JsProof.Test262.AsyncSelf.Pass
#print axioms JsProof.Test262.AsyncSelf.verified
#print axioms JsProof.Test262.AsyncSelf.Pass.replay
