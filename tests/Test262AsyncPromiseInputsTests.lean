import Test262Reflexivity
import Test262AsyncPromiseInputs
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPromiseInputs.Tests

private def verdict (helpers : Bool) (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse helpers input | return "unsupported"
  let some last := f.run | return "blocked"
  if f.complete last then return "passed"
  let w := last.state.world
  if !w.tasks.queue.isEmpty then return "unfinished"
  if !w.tasks.unhandled.isEmpty then return "unhandled"
  match w.host.reports with
  | [] =>
    if let some (.pending _) := w.tasks.lookup last.context.origin.cap.dest then return "pending"
    return "missing"
  | [v] =>
    if v.truth then return "failed"
    if v == Async.undef then return "unrelated"
    return "masked"
  | _ => return "duplicate"

private def src_identity := "var x={};var y={};Promise.all([x,y]).then(function(xs){assert.sameValue(xs[0],x);assert.sameValue(xs[1],y);}).then($DONE,$DONE);"
theorem identity : verdict false src_identity = "passed" := by kernel_rfl

private def src_wrongOrder := "var x={};var y={};Promise.all([x,y]).then(function(xs){assert.sameValue(xs[0],x);assert.sameValue(xs[1],x);}).then($DONE,$DONE);"
theorem wrongOrder : verdict false src_wrongOrder = "failed" := by kernel_rfl

private def src_wrongLength := "Promise.all([1]).then(function(xs){assert.sameValue(xs.length,2);}).then($DONE,$DONE);"
theorem wrongLength : verdict false src_wrongLength = "failed" := by kernel_rfl

private def src_notFresh := "var arg=[];Promise.all(arg).then(function(xs){assert.notSameValue(xs,arg);}).then($DONE,$DONE);"
theorem notFresh : verdict false src_notFresh = "passed" := by kernel_rfl

private def src_before := "var r,p=new Promise(function(a,b){r=a;});r(7);Promise.race([p,1]).then(function(xs){assert.sameValue(xs,7);}).then($DONE,$DONE);"
theorem before : verdict false src_before = "passed" := by kernel_rfl

private def src_after := "var r,p=new Promise(function(a,b){r=a;});Promise.race([p,1]).then(function(xs){assert.sameValue(xs,1);}).then($DONE,$DONE);r(7);"
theorem after : verdict false src_after = "passed" := by kernel_rfl

private def src_swapped := "var r,p=new Promise(function(a,b){r=a;});Promise.race([p,1]).then(function(xs){assert.sameValue(xs,7);}).then($DONE,$DONE);r(7);"
theorem swapped : verdict false src_swapped = "failed" := by kernel_rfl

private def src_silentInput := "var r,p=new Promise(function(a,b){r=a;});Promise.race([p]).then(function(xs){assert.sameValue(xs,7);}).then($DONE,$DONE);"
theorem silentInput : verdict false src_silentInput = "pending" := by kernel_rfl

private def src_unrelated := "var r,p=new Promise(function(a,b){r=a;});Promise.all([]).then(function(xs){assert.sameValue(xs.length,0);}).then($DONE,$DONE);"
theorem unrelated : verdict false src_unrelated = "unrelated" := by kernel_rfl

private def src_settled := "var p=Promise.reject(8);Promise.allSettled([p,1]).then(function(xs){checkSettledPromises(xs,[{status:'rejected',reason:8},{status:'fulfilled',value:1}]);}).then($DONE,$DONE);"
theorem settled : verdict true src_settled = "passed" := by kernel_rfl

private def src_settledWrong := "var p=Promise.reject(8);Promise.allSettled([p,1]).then(function(xs){checkSettledPromises(xs,[{status:'rejected',reason:6},{status:'fulfilled',value:1}]);}).then($DONE,$DONE);"
theorem settledWrong : verdict true src_settledWrong = "failed" := by kernel_rfl

private def src_statusWrong := "var p=Promise.reject(8);Promise.allSettled([p,1]).then(function(xs){checkSettledPromises(xs,[{status:'fulfilled',value:8},{status:'fulfilled',value:1}]);}).then($DONE,$DONE);"
theorem statusWrong : verdict true src_statusWrong = "failed" := by kernel_rfl

private def src_payloadKey := "var p=Promise.reject(8);Promise.allSettled([p,1]).then(function(xs){checkSettledPromises(xs,[{status:'rejected',value:8},{status:'fulfilled',value:1}]);}).then($DONE,$DONE);"
theorem payloadKey : verdict true src_payloadKey = "unsupported" := by kernel_rfl

private def src_missingHelper := "var p=Promise.reject(8);Promise.allSettled([p,1]).then(function(xs){checkSettledPromises(xs,[{status:'rejected',reason:8},{status:'fulfilled',value:1}]);}).then($DONE,$DONE);"
theorem missingHelper : verdict false src_missingHelper = "unsupported" := by kernel_rfl

private def src_spuriousHelper := "var x={};var y={};Promise.all([x,y]).then(function(xs){assert.sameValue(xs[0],x);assert.sameValue(xs[1],y);}).then($DONE,$DONE);"
theorem spuriousHelper : verdict true src_spuriousHelper = "unsupported" := by kernel_rfl

private def src_masked := "var p=Promise.reject(0);Promise.race([p]).then(function(xs){assert.sameValue(xs,3);}).then($DONE,$DONE);"
theorem masked : verdict false src_masked = "masked" := by kernel_rfl

private def src_direct := "Promise.all([1]).then(function(xs){if(xs[0]!==1){$DONE('wrong');return;}$DONE();},function(){$DONE('unexpected');});"
theorem direct : verdict false src_direct = "passed" := by kernel_rfl

private def src_early := "Promise.all([1]).then(function(xs){if(xs[0]!==2){$DONE('wrong');return;}$DONE();},function(){$DONE('unexpected');});"
theorem early : verdict false src_early = "failed" := by kernel_rfl

private def src_pulse := "Promise.race([]).then(function(){throw new Test262Error('settled');},function(){throw new Test262Error('settled');}).then($DONE,$DONE);Promise.resolve().then().then().then($DONE,$DONE);"
theorem pulse : verdict false src_pulse = "passed" := by kernel_rfl

private def src_wrongPulse := "var r,p=new Promise(function(a,b){r=a;});Promise.race([p]).then(function(){throw new Test262Error('settled');},function(){throw new Test262Error('settled');}).then($DONE,$DONE);Promise.resolve().then().then().then($DONE,$DONE);"
theorem wrongPulse : verdict false src_wrongPulse = "unrelated" := by kernel_rfl

private def src_missingPulse := "Promise.race([]).then(function(){throw new Test262Error('settled');},function(){throw new Test262Error('settled');}).then($DONE,$DONE);"
theorem missingPulse : verdict false src_missingPulse = "unsupported" := by kernel_rfl

private def src_missingLink := "Promise.race([]).then(function(){throw new Test262Error('settled');},function(){throw new Test262Error('settled');}).then($DONE,$DONE);Promise.resolve().then().then($DONE,$DONE);"
theorem missingLink : verdict false src_missingLink = "unsupported" := by kernel_rfl

private def src_getter := "var iterThrows={};Object.defineProperty(iterThrows,Symbol.iterator,{get:function(){throw new Error('bad');}});Promise.all(iterThrows).then(function(){throw new Test262Error('settled');},function(e){assert(!!(e instanceof Error));}).then($DONE,$DONE);"
theorem getter : verdict false src_getter = "passed" := by kernel_rfl

private def src_wrongType := "var iterThrows={};Object.defineProperty(iterThrows,Symbol.iterator,{get:function(){throw new Error('bad');}});Promise.all(iterThrows).then(function(){throw new Test262Error('settled');},function(e){assert(!!(e instanceof TypeError));}).then($DONE,$DONE);"
theorem wrongType : verdict false src_wrongType = "failed" := by kernel_rfl

private def src_lineBreak := "var iterThrows={};Object.defineProperty(iterThrows,Symbol.iterator,{get:function(){throw/*\n*/new Error('bad');}});Promise.all(iterThrows).then(function(){throw new Test262Error('settled');},function(e){assert(!!(e instanceof Error));}).then($DONE,$DONE);"
theorem lineBreak : verdict false src_lineBreak = "unsupported" := by kernel_rfl

private def src_shadowed := "var x={};var y={};Promise.all([x,y]).then(function(x){assert.sameValue(x[0],x);assert.sameValue(x[1],y);}).then($DONE,$DONE);"
theorem shadowed : verdict false src_shadowed = "unsupported" := by kernel_rfl

private def src_reserved := "var Object={};var x={};var y={};Promise.all([x,y]).then(function(xs){assert.sameValue(xs[0],x);assert.sameValue(xs[1],y);}).then($DONE,$DONE);"
theorem reserved : verdict false src_reserved = "unsupported" := by kernel_rfl

private def src_misnamed := "var x={};var y={};Promise.all([x,y]).then(function(xs){assert.sameValue(xs[0],unbound);assert.sameValue(xs[1],y);}).then($DONE,$DONE);"
theorem misnamed : verdict false src_misnamed = "unsupported" := by kernel_rfl

private def src_sideEffect := "var x={};var y={};Promise.all([x,y]).then(function(xs){assert.sameValue(xs[0],x.foo());assert.sameValue(xs[1],y);}).then($DONE,$DONE);"
theorem sideEffect : verdict false src_sideEffect = "unsupported" := by kernel_rfl

private def src_sparse := "var x={};var y={};Promise.all([x,,y]).then(function(xs){assert.sameValue(xs[0],x);assert.sameValue(xs[1],y);}).then($DONE,$DONE);"
theorem sparse : verdict false src_sparse = "unsupported" := by kernel_rfl

private def src_badSave := "var r,p=new Promise(function(a,b){r=a;});Promise.all([p]).then(function(xs){assert.sameValue(xs[0],7);}).then($DONE,$DONE);z(7);"
theorem badSave : verdict false src_badSave = "unsupported" := by kernel_rfl

private def src_trailing := "var x={};var y={};Promise.all([x,y]).then(function(xs){assert.sameValue(xs[0],x);assert.sameValue(xs[1],y);}).then($DONE,$DONE);$DONE();"
theorem trailing : verdict false src_trailing = "unsupported" := by kernel_rfl

private def src_arrowLine := "Promise.any([1]).then((a)\n=>{assert.sameValue(a,1);}).then($DONE,$DONE);"
theorem arrowLine : verdict false src_arrowLine = "unsupported" := by kernel_rfl

end JsProof.Test262.AsyncPromiseInputs.Tests

#print axioms JsProof.Test262.AsyncPromiseInputs.Bad
#print axioms JsProof.Test262.AsyncPromiseInputs.Source
#print axioms JsProof.Test262.AsyncPromiseInputs.Probe
#print axioms JsProof.Test262.AsyncPromiseInputs.Assertion
#print axioms JsProof.Test262.AsyncPromiseInputs.Alternative
#print axioms JsProof.Test262.AsyncPromiseInputs.Client
#print axioms JsProof.Test262.AsyncPromiseInputs.File
#print axioms JsProof.Test262.AsyncPromiseInputs.Fault
#print axioms JsProof.Test262.AsyncPromiseInputs.Failure
#print axioms JsProof.Test262.AsyncPromiseInputs.Origin
#print axioms JsProof.Test262.AsyncPromiseInputs.Origin.cap
#print axioms JsProof.Test262.AsyncPromiseInputs.Context
#print axioms JsProof.Test262.AsyncPromiseInputs.Snapshot
#print axioms JsProof.Test262.AsyncPromiseInputs.marker
#print axioms JsProof.Test262.AsyncPromiseInputs.hostLink
#print axioms JsProof.Test262.AsyncPromiseInputs.tag
#print axioms JsProof.Test262.AsyncPromiseInputs.Bad.iterator
#print axioms JsProof.Test262.AsyncPromiseInputs.uncallable
#print axioms JsProof.Test262.AsyncPromiseInputs.abrupt_lookup
#print axioms JsProof.Test262.AsyncPromiseInputs.abrupt_next
#print axioms JsProof.Test262.AsyncPromiseInputs.missing
#print axioms JsProof.Test262.AsyncPromiseInputs.missing_total
#print axioms JsProof.Test262.AsyncPromiseInputs.Fault.obtain
#print axioms JsProof.Test262.AsyncPromiseInputs.reject
#print axioms JsProof.Test262.AsyncPromiseInputs.readArray
#print axioms JsProof.Test262.AsyncPromiseInputs.dense
#print axioms JsProof.Test262.AsyncPromiseInputs.argumentState
#print axioms JsProof.Test262.AsyncPromiseInputs.acquire
#print axioms JsProof.Test262.AsyncPromiseInputs.eager_iff
#print axioms JsProof.Test262.AsyncPromiseInputs.Spec
#print axioms JsProof.Test262.AsyncPromiseInputs.fixed
#print axioms JsProof.Test262.AsyncPromiseInputs.Record
#print axioms JsProof.Test262.AsyncPromiseInputs.record
#print axioms JsProof.Test262.AsyncPromiseInputs.Record.matches
#print axioms JsProof.Test262.AsyncPromiseInputs.matches_iff
#print axioms JsProof.Test262.AsyncPromiseInputs.records
#print axioms JsProof.Test262.AsyncPromiseInputs.Ordered
#print axioms JsProof.Test262.AsyncPromiseInputs.records_iff
#print axioms JsProof.Test262.AsyncPromiseInputs.outputArray
#print axioms JsProof.Test262.AsyncPromiseInputs.testInstance
#print axioms JsProof.Test262.AsyncPromiseInputs.inspect
#print axioms JsProof.Test262.AsyncPromiseInputs.helper_iff
#print axioms JsProof.Test262.AsyncPromiseInputs.Client.direct
#print axioms JsProof.Test262.AsyncPromiseInputs.announced
#print axioms JsProof.Test262.AsyncPromiseInputs.onFailure
#print axioms JsProof.Test262.AsyncPromiseInputs.onSuccess
#print axioms JsProof.Test262.AsyncPromiseInputs.inspectBody
#print axioms JsProof.Test262.AsyncPromiseInputs.other
#print axioms JsProof.Test262.AsyncPromiseInputs.observer
#print axioms JsProof.Test262.AsyncPromiseInputs.watch
#print axioms JsProof.Test262.AsyncPromiseInputs.stop_on_failure
#print axioms JsProof.Test262.AsyncPromiseInputs.inspect_effect
#print axioms JsProof.Test262.AsyncPromiseInputs.other_effect
#print axioms JsProof.Test262.AsyncPromiseInputs.observer_effect
#print axioms JsProof.Test262.AsyncPromiseInputs.watch_effect
#print axioms JsProof.Test262.AsyncPromiseInputs.watch_rejected
#print axioms JsProof.Test262.AsyncPromiseInputs.root
#print axioms JsProof.Test262.AsyncPromiseInputs.prefixRun
#print axioms JsProof.Test262.AsyncPromiseInputs.pulse
#print axioms JsProof.Test262.AsyncPromiseInputs.finishSetup
#print axioms JsProof.Test262.AsyncPromiseInputs.postLink
#print axioms JsProof.Test262.AsyncPromiseInputs.attach
#print axioms JsProof.Test262.AsyncPromiseInputs.File.launch
#print axioms JsProof.Test262.AsyncPromiseInputs.launch_iff
#print axioms JsProof.Test262.AsyncPromiseInputs.obtain_effect
#print axioms JsProof.Test262.AsyncPromiseInputs.reject_effect
#print axioms JsProof.Test262.AsyncPromiseInputs.readArray_effect
#print axioms JsProof.Test262.AsyncPromiseInputs.dense_effect
#print axioms JsProof.Test262.AsyncPromiseInputs.acquire_effect
#print axioms JsProof.Test262.AsyncPromiseInputs.prefix_effect
#print axioms JsProof.Test262.AsyncPromiseInputs.pulse_effect
#print axioms JsProof.Test262.AsyncPromiseInputs.finish_effect
#print axioms JsProof.Test262.AsyncPromiseInputs.post_effect
#print axioms JsProof.Test262.AsyncPromiseInputs.attach_effect
#print axioms JsProof.Test262.AsyncPromiseInputs.launch_effect
#print axioms JsProof.Test262.AsyncPromiseInputs.respond
#print axioms JsProof.Test262.AsyncPromiseInputs.dispatch
#print axioms JsProof.Test262.AsyncPromiseInputs.engine
#print axioms JsProof.Test262.AsyncPromiseInputs.dispatch_iff
#print axioms JsProof.Test262.AsyncPromiseInputs.response_effect
#print axioms JsProof.Test262.AsyncPromiseInputs.dispatch_effect
#print axioms JsProof.Test262.AsyncPromiseInputs.job_effects
#print axioms JsProof.Test262.AsyncPromiseInputs.job_promises
#print axioms JsProof.Test262.AsyncPromiseInputs.settled
#print axioms JsProof.Test262.AsyncPromiseInputs.fifo
#print axioms JsProof.Test262.AsyncPromiseInputs.timeline
#print axioms JsProof.Test262.AsyncPromiseInputs.File.run
#print axioms JsProof.Test262.AsyncPromiseInputs.File.Execution
#print axioms JsProof.Test262.AsyncPromiseInputs.File.run_iff
#print axioms JsProof.Test262.AsyncPromiseInputs.File.Execution.unique
#print axioms JsProof.Test262.AsyncPromiseInputs.File.Execution.effects
#print axioms JsProof.Test262.AsyncPromiseInputs.File.Execution.atMostOnce
#print axioms JsProof.Test262.AsyncPromiseInputs.File.Execution.journal
#print axioms JsProof.Test262.AsyncPromiseInputs.Invoked
#print axioms JsProof.Test262.AsyncPromiseInputs.invoked
#print axioms JsProof.Test262.AsyncPromiseInputs.File.Execution.watched
#print axioms JsProof.Test262.AsyncPromiseInputs.resultAt
#print axioms JsProof.Test262.AsyncPromiseInputs.agrees
#print axioms JsProof.Test262.AsyncPromiseInputs.confirms
#print axioms JsProof.Test262.AsyncPromiseInputs.witnessed
#print axioms JsProof.Test262.AsyncPromiseInputs.observed
#print axioms JsProof.Test262.AsyncPromiseInputs.tagged
#print axioms JsProof.Test262.AsyncPromiseInputs.waiting
#print axioms JsProof.Test262.AsyncPromiseInputs.leaf
#print axioms JsProof.Test262.AsyncPromiseInputs.noInput
#print axioms JsProof.Test262.AsyncPromiseInputs.related
#print axioms JsProof.Test262.AsyncPromiseInputs.pending
#print axioms JsProof.Test262.AsyncPromiseInputs.accepted
#print axioms JsProof.Test262.AsyncPromiseInputs.File.complete
#print axioms JsProof.Test262.AsyncPromiseInputs.File.Success
#print axioms JsProof.Test262.AsyncPromiseInputs.File.check
#print axioms JsProof.Test262.AsyncPromiseInputs.File.check_iff
#print axioms JsProof.Test262.AsyncPromiseInputs.resultAt_iff
#print axioms JsProof.Test262.AsyncPromiseInputs.slot_settled
#print axioms JsProof.Test262.AsyncPromiseInputs.waiting_ok
#print axioms JsProof.Test262.AsyncPromiseInputs.leaf_ok
#print axioms JsProof.Test262.AsyncPromiseInputs.Dormant
#print axioms JsProof.Test262.AsyncPromiseInputs.pending_ok
#print axioms JsProof.Test262.AsyncPromiseInputs.Origin.Agrees
#print axioms JsProof.Test262.AsyncPromiseInputs.agrees_ok
#print axioms JsProof.Test262.AsyncPromiseInputs.Delivered
#print axioms JsProof.Test262.AsyncPromiseInputs.observed_ok
#print axioms JsProof.Test262.AsyncPromiseInputs.Observations
#print axioms JsProof.Test262.AsyncPromiseInputs.File.Post
#print axioms JsProof.Test262.AsyncPromiseInputs.File.Success.post
#print axioms JsProof.Test262.AsyncPromiseInputs.File.Success.quiet
#print axioms JsProof.Test262.AsyncPromiseInputs.File.Success.empty_race
#print axioms JsProof.Test262.AsyncPromiseInputs.Tokens
#print axioms JsProof.Test262.AsyncPromiseInputs.Reader
#print axioms JsProof.Test262.AsyncPromiseInputs.lexAll
#print axioms JsProof.Test262.AsyncPromiseInputs.Input
#print axioms JsProof.Test262.AsyncPromiseInputs.exception
#print axioms JsProof.Test262.AsyncPromiseInputs.nestedGetter
#print axioms JsProof.Test262.AsyncPromiseInputs.getter
#print axioms JsProof.Test262.AsyncPromiseInputs.saved
#print axioms JsProof.Test262.AsyncPromiseInputs.special
#print axioms JsProof.Test262.AsyncPromiseInputs.plain
#print axioms JsProof.Test262.AsyncPromiseInputs.initializerOK
#print axioms JsProof.Test262.AsyncPromiseInputs.validBlock
#print axioms JsProof.Test262.AsyncPromiseInputs.ordinary
#print axioms JsProof.Test262.AsyncPromiseInputs.commands
#print axioms JsProof.Test262.AsyncPromiseInputs.values
#print axioms JsProof.Test262.AsyncPromiseInputs.argument
#print axioms JsProof.Test262.AsyncPromiseInputs.Target
#print axioms JsProof.Test262.AsyncPromiseInputs.readTarget
#print axioms JsProof.Test262.AsyncPromiseInputs.right
#print axioms JsProof.Test262.AsyncPromiseInputs.status
#print axioms JsProof.Test262.AsyncPromiseInputs.properties
#print axioms JsProof.Test262.AsyncPromiseInputs.specs
#print axioms JsProof.Test262.AsyncPromiseInputs.field
#print axioms JsProof.Test262.AsyncPromiseInputs.testSame
#print axioms JsProof.Test262.AsyncPromiseInputs.testClass
#print axioms JsProof.Test262.AsyncPromiseInputs.readProbe
#print axioms JsProof.Test262.AsyncPromiseInputs.assertion
#print axioms JsProof.Test262.AsyncPromiseInputs.condition
#print axioms JsProof.Test262.AsyncPromiseInputs.errorReport
#print axioms JsProof.Test262.AsyncPromiseInputs.directBody
#print axioms JsProof.Test262.AsyncPromiseInputs.Arm
#print axioms JsProof.Test262.AsyncPromiseInputs.params
#print axioms JsProof.Test262.AsyncPromiseInputs.arm
#print axioms JsProof.Test262.AsyncPromiseInputs.pair
#print axioms JsProof.Test262.AsyncPromiseInputs.host
#print axioms JsProof.Test262.AsyncPromiseInputs.readClient
#print axioms JsProof.Test262.AsyncPromiseInputs.Client.helper
#print axioms JsProof.Test262.AsyncPromiseInputs.readFile
#print axioms JsProof.Test262.AsyncPromiseInputs.parse
#print axioms JsProof.Test262.AsyncPromiseInputs.parse_iff
#print axioms JsProof.Test262.AsyncPromiseInputs.Pass
#print axioms JsProof.Test262.AsyncPromiseInputs.pass
#print axioms JsProof.Test262.AsyncPromiseInputs.Pass.checked
#print axioms JsProof.Test262.AsyncPromiseInputs.Pass.completed
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.identity
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.wrongOrder
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.wrongLength
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.notFresh
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.before
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.after
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.swapped
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.silentInput
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.unrelated
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.settled
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.settledWrong
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.statusWrong
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.payloadKey
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.missingHelper
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.spuriousHelper
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.masked
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.direct
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.early
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.pulse
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.wrongPulse
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.missingPulse
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.missingLink
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.getter
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.wrongType
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.lineBreak
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.shadowed
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.reserved
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.misnamed
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.sideEffect
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.sparse
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.badSave
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.trailing
#print axioms JsProof.Test262.AsyncPromiseInputs.Tests.arrowLine
