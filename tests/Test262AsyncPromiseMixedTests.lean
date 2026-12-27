import Test262Reflexivity
import Test262AsyncPromiseMixed
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPromiseMixed.Tests

private def verdict (helpers : Bool) (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse helpers input | return "unsupported"
  let some last := f.run | return "blocked"
  if f.complete last then return "passed"
  let w := last.state.world
  if !w.tasks.queue.isEmpty then return "unfinished"
  match w.host.reports with
  | [] => return "missing"
  | [v] =>
    if v.truth then
      if !w.tasks.unhandled.isEmpty then return "unhandledReported"
      return "failed"
    return "masked"
  | _ => return "duplicate"

private def src_nativeCleanupDelays := "let a=Promise.resolve('a').finally(v=>v);let b=Promise.resolve('b').then(v=>v);Promise.race([a,b]).then(winner=>{assert.sameValue(winner,'b');}).then($DONE,$DONE);"
theorem nativeCleanupDelays : verdict false src_nativeCleanupDelays = "passed" := by kernel_rfl

private def src_falseSourceOrder := "let a=Promise.resolve('a').finally(v=>v);let b=Promise.resolve('b').then(v=>v);Promise.race([a,b]).then(winner=>{assert.sameValue(winner,'a');}).then($DONE,$DONE);"
theorem falseSourceOrder : verdict false src_falseSourceOrder = "failed" := by kernel_rfl

private def src_catchBeforeCleanup := "let a=Promise.reject(2).catch(v=>v*3);let b=Promise.resolve(1).finally(v=>v);Promise.race([a,b]).then(winner=>{assert.sameValue(winner,6);}).then($DONE,$DONE);"
theorem catchBeforeCleanup : verdict false src_catchBeforeCleanup = "passed" := by kernel_rfl

private def src_firstAlreadyQueued := "let a=Promise.resolve(1).then(v=>v);let b=Promise.resolve('x');Promise.race([a,b]).then(winner=>{assert.sameValue(winner,'x');}).then($DONE,$DONE);"
theorem firstAlreadyQueued : verdict false src_firstAlreadyQueued = "passed" := by kernel_rfl

private def src_earlierAbrupt := "let a=Promise.resolve(2).then(v=>{throw v});let b=Promise.resolve('b').then(v=>v);Promise.race([a,b]).then(winner=>{assert.sameValue(winner,'b');}).then($DONE,$DONE);"
theorem earlierAbrupt : verdict false src_earlierAbrupt = "failed" := by kernel_rfl

private def src_maskedRejection := "let a=Promise.reject(0).then(()=>0);let b=Promise.resolve('b').then(v=>v);Promise.race([a,b]).then(winner=>{assert.sameValue(winner,'b');}).then($DONE,$DONE);"
theorem maskedRejection : verdict false src_maskedRejection = "masked" := by kernel_rfl

private def src_mixedRecords := "var p0=Promise.resolve(1).then(v=>v+2);var p1=Promise.reject('x').finally((v)=>{throw v});Promise.allSettled([p0,p1]).then(function(settled){checkSettledPromises(settled,[{status:'fulfilled',value:3},{status:'rejected',reason:undefined}]);}).then($DONE,$DONE);"
theorem mixedRecords : verdict true src_mixedRecords = "passed" := by kernel_rfl

private def src_wrongSum := "var p0=Promise.resolve(1).then(v=>v+2);var p1=Promise.reject('x').finally((v)=>{throw v});Promise.allSettled([p0,p1]).then(function(settled){checkSettledPromises(settled,[{status:'fulfilled',value:2},{status:'rejected',reason:undefined}]);}).then($DONE,$DONE);"
theorem wrongSum : verdict true src_wrongSum = "failed" := by kernel_rfl

private def src_zeroArgument := "var p0=Promise.resolve(1).then(v=>v+2);var p1=Promise.reject('x').finally((v)=>{throw v});Promise.allSettled([p0,p1]).then(function(settled){checkSettledPromises(settled,[{status:'fulfilled',value:3},{status:'rejected',reason:'x'}]);}).then($DONE,$DONE);"
theorem zeroArgument : verdict true src_zeroArgument = "failed" := by kernel_rfl

private def src_wrongRecordOrder := "var p0=Promise.resolve(1).then(v=>v+2);var p1=Promise.reject('x').finally((v)=>{throw v});Promise.allSettled([p1,p0]).then(function(settled){checkSettledPromises(settled,[{status:'fulfilled',value:3},{status:'rejected',reason:undefined}]);}).then($DONE,$DONE);"
theorem wrongRecordOrder : verdict true src_wrongRecordOrder = "unsupported" := by kernel_rfl

private def src_wrongStatusKey := "var p0=Promise.resolve(1).then(v=>v+2);var p1=Promise.reject('x').finally((v)=>{throw v});Promise.allSettled([p0,p1]).then(function(settled){checkSettledPromises(settled,[{status:'fulfilled',value:3},{status:'rejected',value:undefined}]);}).then($DONE,$DONE);"
theorem wrongStatusKey : verdict true src_wrongStatusKey = "unsupported" := by kernel_rfl

private def src_shiftedLength := "var p0=Promise.resolve(1).then(v=>v+2);var p1=Promise.reject('x').finally((v)=>{throw v});Promise.allSettled([p0,p1]).then(function(settled){checkSettledPromises(settled,[{status:'fulfilled',value:3}]);}).then($DONE,$DONE);"
theorem shiftedLength : verdict true src_shiftedLength = "failed" := by kernel_rfl

private def src_reused := "let fulfillables=[new Promise((_,reject)=>reject('z')),Promise.resolve(Promise.reject('x').catch(v=>v))];Promise.any(fulfillables).then((resolution)=>{assert.sameValue(resolution,'x');}).then($DONE,$DONE);"
theorem reused : verdict false src_reused = "passed" := by kernel_rfl

private def src_wrongCatch := "let fulfillables=[new Promise((_,reject)=>reject('z')),Promise.resolve(Promise.reject('x').catch(v=>v))];Promise.any(fulfillables).then((resolution)=>{assert.sameValue(resolution,'z');}).then($DONE,$DONE);"
theorem wrongCatch : verdict false src_wrongCatch = "failed" := by kernel_rfl

private def src_pairSelect := "let fulfillables=[new Promise((_,reject)=>reject('z')),Promise.resolve(Promise.reject('x').then(()=>1,v=>v))];Promise.any(fulfillables).then((resolution)=>{assert.sameValue(resolution,'x');}).then($DONE,$DONE);"
theorem pairSelect : verdict false src_pairSelect = "passed" := by kernel_rfl

private def src_pairNoReject := "let fulfillables=[new Promise((_,reject)=>reject('z')),Promise.resolve(Promise.resolve('x').then(v=>v,()=>1))];Promise.any(fulfillables).then((resolution)=>{assert.sameValue(resolution,'x');}).then($DONE,$DONE);"
theorem pairNoReject : verdict false src_pairNoReject = "passed" := by kernel_rfl

private def src_sourceIndexedErrors := "let rejections=[Promise.all([Promise.reject('a')]),Promise.reject('b')];Promise.any(rejections).then(()=>$DONE('unwanted'),error=>{assert.sameValue(error.errors.length,rejections.length);assert.sameValue(error.errors.join(''),'ab');}).then($DONE,$DONE);"
theorem sourceIndexedErrors : verdict false src_sourceIndexedErrors = "passed" := by kernel_rfl

private def src_firstArrival := "let rejections=[Promise.all([Promise.reject('a')]),Promise.reject('b')];Promise.any(rejections).then(()=>$DONE('unwanted'),error=>{assert.sameValue(error.errors.length,rejections.length);assert.sameValue(error.errors.join(''),'ba');}).then($DONE,$DONE);"
theorem firstArrival : verdict false src_firstArrival = "failed" := by kernel_rfl

private def src_unicodeJoined := "let rejections=[Promise.all([Promise.reject('😀')]),Promise.reject('a')];Promise.any(rejections).then(()=>$DONE('unwanted'),error=>{assert.sameValue(error.errors.length,rejections.length);assert.sameValue(error.errors.join(''),'😀a');}).then($DONE,$DONE);"
theorem unicodeJoined : verdict false src_unicodeJoined = "passed" := by kernel_rfl

private def src_unexpectedFulfillment := "let rejections=[Promise.all([Promise.reject('a')]),Promise.resolve('b')];Promise.any(rejections).then(()=>$DONE('unwanted'),error=>{assert.sameValue(error.errors.length,rejections.length);assert.sameValue(error.errors.join(''),'ab');}).then($DONE,$DONE);"
theorem unexpectedFulfillment : verdict false src_unexpectedFulfillment = "duplicate" := by kernel_rfl

private def src_unsupportedNumericJoin := "let rejections=[Promise.all([Promise.reject(1)]),Promise.reject('b')];Promise.any(rejections).then(()=>$DONE('unwanted'),error=>{assert.sameValue(error.errors.length,rejections.length);assert.sameValue(error.errors.join(''),'ab');}).then($DONE,$DONE);"
theorem unsupportedNumericJoin : verdict false src_unsupportedNumericJoin = "blocked" := by kernel_rfl

private def src_unsupportedTextConcat := "let a=Promise.resolve('a').then(v=>v+1);let b=Promise.resolve('b').then(v=>v);Promise.race([a,b]).then(winner=>{assert.sameValue(winner,'b');}).then($DONE,$DONE);"
theorem unsupportedTextConcat : verdict false src_unsupportedTextConcat = "blocked" := by kernel_rfl

private def src_unsafeInteger := "let a=Promise.resolve(9007199254740991).then(v=>v*2);let b=Promise.resolve('b').then(v=>v);Promise.race([a,b]).then(winner=>{assert.sameValue(winner,'b');}).then($DONE,$DONE);"
theorem unsafeInteger : verdict false src_unsafeInteger = "blocked" := by kernel_rfl

private def src_missingHelper := "var p0=Promise.resolve(1).then(v=>v+2);var p1=Promise.reject('x').finally((v)=>{throw v});Promise.allSettled([p0,p1]).then(function(settled){checkSettledPromises(settled,[{status:'fulfilled',value:3},{status:'rejected',reason:undefined}]);}).then($DONE,$DONE);"
theorem missingHelper : verdict false src_missingHelper = "unsupported" := by kernel_rfl

private def src_wrongProfile := "let a=Promise.resolve('a').finally(v=>v);let b=Promise.resolve('b').then(v=>v);Promise.race([a,b]).then(winner=>{assert.sameValue(winner,'b');}).then($DONE,$DONE);"
theorem wrongProfile : verdict true src_wrongProfile = "unsupported" := by kernel_rfl

private def src_unsupportedArrowLine := "let a=Promise.resolve('a').finally(v/*\n*/=>v);let b=Promise.resolve('b').then(v=>v);Promise.race([a,b]).then(winner=>{assert.sameValue(winner,'b');}).then($DONE,$DONE);"
theorem unsupportedArrowLine : verdict false src_unsupportedArrowLine = "unsupported" := by kernel_rfl

private def src_throwLine := "var p0=Promise.resolve(1).then(v=>v+2);var p1=Promise.reject('x').finally((v)=>{throw\nv});Promise.allSettled([p0,p1]).then(function(settled){checkSettledPromises(settled,[{status:'fulfilled',value:3},{status:'rejected',reason:undefined}]);}).then($DONE,$DONE);"
theorem throwLine : verdict true src_throwLine = "unsupported" := by kernel_rfl

private def src_wrongResolution := "let fulfillables=[new Promise((_,reject)=>reject('z')),Promise.resolve(Promise.reject('x').catch(v=>v))];Promise.any(fulfillables).then((resolution)=>{assert.sameValue(winner,'x');}).then($DONE,$DONE);"
theorem wrongResolution : verdict false src_wrongResolution = "unsupported" := by kernel_rfl

private def src_receiverCollision := "let fulfillables=[new Promise((reject,reject)=>reject('z')),Promise.resolve(Promise.reject('x').catch(v=>v))];Promise.any(fulfillables).then((resolution)=>{assert.sameValue(resolution,'x');}).then($DONE,$DONE);"
theorem receiverCollision : verdict false src_receiverCollision = "unsupported" := by kernel_rfl

private def src_unboundArgument := "let a=Promise.resolve('a').finally(()=>v);let b=Promise.resolve('b').then(v=>v);Promise.race([a,b]).then(winner=>{assert.sameValue(winner,'b');}).then($DONE,$DONE);"
theorem unboundArgument : verdict false src_unboundArgument = "unsupported" := by kernel_rfl

private def src_repeatedDeclaration := "let a=Promise.resolve('a').finally(v=>v);var a=Promise.resolve('b').then(v=>v);Promise.race([a,b]).then(winner=>{assert.sameValue(winner,'b');}).then($DONE,$DONE);"
theorem repeatedDeclaration : verdict false src_repeatedDeclaration = "unsupported" := by kernel_rfl

private def src_shadowAssert := "let assert=Promise.resolve('a').finally(v=>v);let b=Promise.resolve('b').then(v=>v);Promise.race([assert,b]).then(winner=>{assert.sameValue(winner,'b');}).then($DONE,$DONE);"
theorem shadowAssert : verdict false src_shadowAssert = "unsupported" := by kernel_rfl

private def src_shadowPromise := "let Promise=Promise.resolve('a').finally(v=>v);let b=Promise.resolve('b').then(v=>v);Promise.race([Promise,b]).then(winner=>{assert.sameValue(winner,'b');}).then($DONE,$DONE);"
theorem shadowPromise : verdict false src_shadowPromise = "unsupported" := by kernel_rfl

private def src_mutatedDestination := "let a=Promise.resolve('a').finally(v=>v);let b=Promise.resolve('b').then(v=>v);Promise.race([a,a]).then(winner=>{assert.sameValue(winner,'b');}).then($DONE,$DONE);"
theorem mutatedDestination : verdict false src_mutatedDestination = "unsupported" := by kernel_rfl

private def src_wrongArrayName := "let rejections=[Promise.all([Promise.reject('a')]),Promise.reject('b')];Promise.any(rejections).then(()=>$DONE('unwanted'),error=>{assert.sameValue(error.errors.length,fulfillables.length);assert.sameValue(error.errors.join(''),'ab');}).then($DONE,$DONE);"
theorem wrongArrayName : verdict false src_wrongArrayName = "unsupported" := by kernel_rfl

private def src_separator := "let rejections=[Promise.all([Promise.reject('a')]),Promise.reject('b')];Promise.any(rejections).then(()=>$DONE('unwanted'),error=>{assert.sameValue(error.errors.length,rejections.length);assert.sameValue(error.errors.join(','),'ab');}).then($DONE,$DONE);"
theorem separator : verdict false src_separator = "unsupported" := by kernel_rfl

private def src_unexpectedMethod := "let a=Promise.resolve('a').fin(v=>v);let b=Promise.resolve('b').then(v=>v);Promise.race([a,b]).then(winner=>{assert.sameValue(winner,'b');}).then($DONE,$DONE);"
theorem unexpectedMethod : verdict false src_unexpectedMethod = "unsupported" := by kernel_rfl

private def src_unsupportedAdditional := "let a=Promise.resolve('a').finally(v=>v);let b=Promise.resolve('b').then(v=>v);Promise.race([a,b]).then(winner=>{assert.sameValue(winner,'b');}).then($DONE,$DONE);$DONE();"
theorem unsupportedAdditional : verdict false src_unsupportedAdditional = "unsupported" := by kernel_rfl

end JsProof.Test262.AsyncPromiseMixed.Tests

#print axioms JsProof.Test262.AsyncPromiseMixed.Atom
#print axioms JsProof.Test262.AsyncPromiseMixed.Atom.value
#print axioms JsProof.Test262.AsyncPromiseMixed.Seed
#print axioms JsProof.Test262.AsyncPromiseMixed.Arithmetic
#print axioms JsProof.Test262.AsyncPromiseMixed.Operand
#print axioms JsProof.Test262.AsyncPromiseMixed.Body
#print axioms JsProof.Test262.AsyncPromiseMixed.Reaction
#print axioms JsProof.Test262.AsyncPromiseMixed.Input
#print axioms JsProof.Test262.AsyncPromiseMixed.Watch
#print axioms JsProof.Test262.AsyncPromiseMixed.File
#print axioms JsProof.Test262.AsyncPromiseMixed.File.helper
#print axioms JsProof.Test262.AsyncPromiseMixed.Rule
#print axioms JsProof.Test262.AsyncPromiseMixed.Rules
#print axioms JsProof.Test262.AsyncPromiseMixed.Context
#print axioms JsProof.Test262.AsyncPromiseMixed.Snapshot
#print axioms JsProof.Test262.AsyncPromiseMixed.File.initial
#print axioms JsProof.Test262.AsyncPromiseMixed.Arithmetic.apply
#print axioms JsProof.Test262.AsyncPromiseMixed.Seed.natural
#print axioms JsProof.Test262.AsyncPromiseMixed.compute
#print axioms JsProof.Test262.AsyncPromiseMixed.Units
#print axioms JsProof.Test262.AsyncPromiseMixed.exact_arithmetic
#print axioms JsProof.Test262.AsyncPromiseMixed.sum
#print axioms JsProof.Test262.AsyncPromiseMixed.product
#print axioms JsProof.Test262.AsyncPromiseMixed.expression
#print axioms JsProof.Test262.AsyncPromiseMixed.arithmetic_operand
#print axioms JsProof.Test262.AsyncPromiseMixed.Body.handler
#print axioms JsProof.Test262.AsyncPromiseMixed.compile
#print axioms JsProof.Test262.AsyncPromiseMixed.invoke
#print axioms JsProof.Test262.AsyncPromiseMixed.invoke_segment
#print axioms JsProof.Test262.AsyncPromiseMixed.recorded
#print axioms JsProof.Test262.AsyncPromiseMixed.skipped_rejection
#print axioms JsProof.Test262.AsyncPromiseMixed.recovery
#print axioms JsProof.Test262.AsyncPromiseMixed.throw_parameter
#print axioms JsProof.Test262.AsyncPromiseMixed.throw_cleanup_parameter
#print axioms JsProof.Test262.AsyncPromiseMixed.normal_cleanup_parameter
#print axioms JsProof.Test262.AsyncPromiseMixed.source
#print axioms JsProof.Test262.AsyncPromiseMixed.register
#print axioms JsProof.Test262.AsyncPromiseMixed.wrap
#print axioms JsProof.Test262.AsyncPromiseMixed.wrapped
#print axioms JsProof.Test262.AsyncPromiseMixed.evaluate
#print axioms JsProof.Test262.AsyncPromiseMixed.inputs
#print axioms JsProof.Test262.AsyncPromiseMixed.source_setup
#print axioms JsProof.Test262.AsyncPromiseMixed.registration
#print axioms JsProof.Test262.AsyncPromiseMixed.evaluation
#print axioms JsProof.Test262.AsyncPromiseMixed.inputs_setup
#print axioms JsProof.Test262.AsyncPromiseMixed.subscribe
#print axioms JsProof.Test262.AsyncPromiseMixed.File.launch
#print axioms JsProof.Test262.AsyncPromiseMixed.subscribed
#print axioms JsProof.Test262.AsyncPromiseMixed.Started
#print axioms JsProof.Test262.AsyncPromiseMixed.launch_ok
#print axioms JsProof.Test262.AsyncPromiseMixed.extras
#print axioms JsProof.Test262.AsyncPromiseMixed.budget
#print axioms JsProof.Test262.AsyncPromiseMixed.errors
#print axioms JsProof.Test262.AsyncPromiseMixed.Joined
#print axioms JsProof.Test262.AsyncPromiseMixed.errors_iff
#print axioms JsProof.Test262.AsyncPromiseMixed.joined_order
#print axioms JsProof.Test262.AsyncPromiseMixed.rejected
#print axioms JsProof.Test262.AsyncPromiseMixed.inspect
#print axioms JsProof.Test262.AsyncPromiseMixed.verify
#print axioms JsProof.Test262.AsyncPromiseMixed.observe
#print axioms JsProof.Test262.AsyncPromiseMixed.watch
#print axioms JsProof.Test262.AsyncPromiseMixed.verify_segment
#print axioms JsProof.Test262.AsyncPromiseMixed.observation_segment
#print axioms JsProof.Test262.AsyncPromiseMixed.watch_segment
#print axioms JsProof.Test262.AsyncPromiseMixed.respond
#print axioms JsProof.Test262.AsyncPromiseMixed.process
#print axioms JsProof.Test262.AsyncPromiseMixed.registered
#print axioms JsProof.Test262.AsyncPromiseMixed.handle
#print axioms JsProof.Test262.AsyncPromiseMixed.engine
#print axioms JsProof.Test262.AsyncPromiseMixed.response_segment
#print axioms JsProof.Test262.AsyncPromiseMixed.process_iff
#print axioms JsProof.Test262.AsyncPromiseMixed.native_case
#print axioms JsProof.Test262.AsyncPromiseMixed.handle_segment
#print axioms JsProof.Test262.AsyncPromiseMixed.job_effects
#print axioms JsProof.Test262.AsyncPromiseMixed.job_promises
#print axioms JsProof.Test262.AsyncPromiseMixed.settled
#print axioms JsProof.Test262.AsyncPromiseMixed.fifo
#print axioms JsProof.Test262.AsyncPromiseMixed.File.run
#print axioms JsProof.Test262.AsyncPromiseMixed.File.Execution
#print axioms JsProof.Test262.AsyncPromiseMixed.File.run_iff
#print axioms JsProof.Test262.AsyncPromiseMixed.File.Execution.unique
#print axioms JsProof.Test262.AsyncPromiseMixed.File.Execution.effects
#print axioms JsProof.Test262.AsyncPromiseMixed.File.Execution.atMostOnce
#print axioms JsProof.Test262.AsyncPromiseMixed.timeline
#print axioms JsProof.Test262.AsyncPromiseMixed.Invoked
#print axioms JsProof.Test262.AsyncPromiseMixed.invoked
#print axioms JsProof.Test262.AsyncPromiseMixed.File.Execution.journal
#print axioms JsProof.Test262.AsyncPromiseMixed.File.Execution.witness
#print axioms JsProof.Test262.AsyncPromiseMixed.File.Execution.watched
#print axioms JsProof.Test262.AsyncPromiseMixed.confirmed
#print axioms JsProof.Test262.AsyncPromiseMixed.Satisfies
#print axioms JsProof.Test262.AsyncPromiseMixed.confirmed_ok
#print axioms JsProof.Test262.AsyncPromiseMixed.resultAt
#print axioms JsProof.Test262.AsyncPromiseMixed.resultAt_iff
#print axioms JsProof.Test262.AsyncPromiseMixed.observed
#print axioms JsProof.Test262.AsyncPromiseMixed.File.complete
#print axioms JsProof.Test262.AsyncPromiseMixed.File.Success
#print axioms JsProof.Test262.AsyncPromiseMixed.File.check
#print axioms JsProof.Test262.AsyncPromiseMixed.File.check_iff
#print axioms JsProof.Test262.AsyncPromiseMixed.Delivered
#print axioms JsProof.Test262.AsyncPromiseMixed.observed_ok
#print axioms JsProof.Test262.AsyncPromiseMixed.File.Post
#print axioms JsProof.Test262.AsyncPromiseMixed.File.Success.post
#print axioms JsProof.Test262.AsyncPromiseMixed.File.Success.observation
#print axioms JsProof.Test262.AsyncPromiseMixed.File.Success.quiet
#print axioms JsProof.Test262.AsyncPromiseMixed.Tokens
#print axioms JsProof.Test262.AsyncPromiseMixed.Reader
#print axioms JsProof.Test262.AsyncPromiseMixed.lexAll
#print axioms JsProof.Test262.AsyncPromiseMixed.arrow
#print axioms JsProof.Test262.AsyncPromiseMixed.literal
#print axioms JsProof.Test262.AsyncPromiseMixed.same
#print axioms JsProof.Test262.AsyncPromiseMixed.host
#print axioms JsProof.Test262.AsyncPromiseMixed.op
#print axioms JsProof.Test262.AsyncPromiseMixed.param
#print axioms JsProof.Test262.AsyncPromiseMixed.operand
#print axioms JsProof.Test262.AsyncPromiseMixed.callback
#print axioms JsProof.Test262.AsyncPromiseMixed.link
#print axioms JsProof.Test262.AsyncPromiseMixed.seed
#print axioms JsProof.Test262.AsyncPromiseMixed.input
#print axioms JsProof.Test262.AsyncPromiseMixed.values
#print axioms JsProof.Test262.AsyncPromiseMixed.declarations
#print axioms JsProof.Test262.AsyncPromiseMixed.readHelper
#print axioms JsProof.Test262.AsyncPromiseMixed.readSame
#print axioms JsProof.Test262.AsyncPromiseMixed.readJoined
#print axioms JsProof.Test262.AsyncPromiseMixed.readGroup
#print axioms JsProof.Test262.AsyncPromiseMixed.readArray
#print axioms JsProof.Test262.AsyncPromiseMixed.readFile
#print axioms JsProof.Test262.AsyncPromiseMixed.parse
#print axioms JsProof.Test262.AsyncPromiseMixed.parse_iff
#print axioms JsProof.Test262.AsyncPromiseMixed.OnlyRejected
#print axioms JsProof.Test262.AsyncPromiseMixed.first_fulfillment
#print axioms JsProof.Test262.AsyncPromiseMixed.no_fulfillment
#print axioms JsProof.Test262.AsyncPromiseMixed.File.Execution.method
#print axioms JsProof.Test262.AsyncPromiseMixed.File.Success.race
#print axioms JsProof.Test262.AsyncPromiseMixed.File.Success.anyWinner
#print axioms JsProof.Test262.AsyncPromiseMixed.File.Success.anyRejected
#print axioms JsProof.Test262.AsyncPromiseMixed.Pass
#print axioms JsProof.Test262.AsyncPromiseMixed.pass
#print axioms JsProof.Test262.AsyncPromiseMixed.Pass.checked
#print axioms JsProof.Test262.AsyncPromiseMixed.Pass.completed
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.nativeCleanupDelays
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.falseSourceOrder
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.catchBeforeCleanup
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.firstAlreadyQueued
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.earlierAbrupt
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.maskedRejection
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.mixedRecords
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.wrongSum
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.zeroArgument
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.wrongRecordOrder
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.wrongStatusKey
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.shiftedLength
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.reused
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.wrongCatch
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.pairSelect
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.pairNoReject
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.sourceIndexedErrors
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.firstArrival
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.unicodeJoined
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.unexpectedFulfillment
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.unsupportedNumericJoin
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.unsupportedTextConcat
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.unsafeInteger
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.missingHelper
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.wrongProfile
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.unsupportedArrowLine
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.throwLine
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.wrongResolution
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.receiverCollision
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.unboundArgument
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.repeatedDeclaration
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.shadowAssert
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.shadowPromise
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.mutatedDestination
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.wrongArrayName
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.separator
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.unexpectedMethod
#print axioms JsProof.Test262.AsyncPromiseMixed.Tests.unsupportedAdditional
