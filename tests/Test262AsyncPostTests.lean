import Test262Reflexivity
import Test262AsyncGenObserve

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPost.Tests
open Values

private def scriptEffects (src : String) (budget : Nat := 128) :
    Option (Option Async.Value × Option Async.Value × Nat × Nat × Bool × Async.Verdict) := do
  let .ok tokens := Async.lexAll src | none
  let p ← Async.parse tokens
  let (m,s) ← Async.scriptRun {} p.statements
  let t ← Async.drain s budget
  return (s.read "x", t.read "x",s.promises.queue.length,
    (Async.notifications t.trace).length,Async.passed t.trace,Async.verdict m t)

private def loopEffects (src : String) (budget : Nat := 128) :
    Option (Nat × Nat × Nat × Nat × Async.Verdict) := do
  let .ok tokens := AsyncGen.lexAll src | none
  let p ← AsyncGen.parse tokens
  let t ← p.run budget
  return (t.count, AsyncGen.pulls t.trace, AsyncGen.fetched t.trace,
    t.remaining.length,t.verdict)

private def number (n : Nat) := some (Async.Value.scalar (.number (Number.ofNat n)))

private def registered := "var x = 0;\nasync function f() { await 1; return 9; }\nvar p = f();\np.then(function(v) { assert.sameValue(v, 9); x = 1; });\np.then(function() { assert.sameValue(x, 1); x = 2; });\np.then(function() { assert.sameValue(x, 2); $DONE(); });"

private def pending := "var p = new Promise(function() {}); async function f() { await p; $DONE(); } f();"

private def duplicate := "$DONE(); Promise.resolve().then($DONE);"

private def lateFailure := "$DONE(); Promise.resolve().then(function(){assert.sameValue(1,2);}).catch(function(){});"

private def empty := "var iterCount = 0; async function* fn() { for await (let [x] of []) { iterCount += 1; } } fn().next().then(() => assert.sameValue(iterCount, 0), $DONE).then($DONE, $DONE);"

private def normal := "var iterCount = 0; var asyncIter = (async function*() { yield* [[],[,],[undefined],[7]]; })(); async function* fn() { for await (let [x = 7] of asyncIter) { assert.sameValue(x,7); iterCount += 1; } } fn().next().then(() => assert.sameValue(iterCount, 4), $DONE).then($DONE, $DONE);"

private def abrupt := "var iterCount = 0; async function fn() { for await (let [x] of [[1],null,[3]]) { iterCount += 1; } } fn().then(() => $DONE(\"Expected rejection\"), ({constructor}) => { assert.sameValue(iterCount,1); assert.sameValue(constructor,TypeError); }).then($DONE,$DONE);"

private def delegate := "var iterCount = 0; var asyncIter = (async function*() { yield* [[1],null,[3]]; })(); async function fn() { for await (let [x] of asyncIter) { iterCount += 1; } } fn().then(() => $DONE(\"Expected rejection\"), ({constructor}) => { assert.sameValue(iterCount,1); assert.sameValue(constructor,TypeError); }).then($DONE,$DONE);"

private def wrongCount := "var iterCount = 0; var asyncIter = (async function*() { yield* [[1],null,[3]]; })(); async function fn() { for await (let [x] of asyncIter) { iterCount += 1; } } fn().then(() => $DONE(\"Expected rejection\"), ({constructor}) => { assert.sameValue(iterCount,2); assert.sameValue(constructor,TypeError); }).then($DONE,$DONE);"

private def wrongType := "var iterCount = 0; async function fn() { for await (let [x] of [[1],null,[3]]) { iterCount += 1; } } fn().then(() => $DONE(\"Expected rejection\"), ({constructor}) => { assert.sameValue(iterCount,1); assert.sameValue(constructor,ReferenceError); }).then($DONE,$DONE);"

theorem writes : scriptEffects registered 4 =
    some (number 0,number 2,1,1,true,.complete) := by kernel_rfl
theorem last_callback_needed : scriptEffects registered 3 = none := by kernel_rfl
theorem pending_is_not_success : scriptEffects pending =
    some (none,none,0,0,true,.missing) := by kernel_rfl
theorem host_twice : scriptEffects duplicate =
    some (none,none,1,2,true,.duplicate) := by kernel_rfl
theorem caught_failure : scriptEffects lateFailure =
    some (none,none,1,1,false,.assertion) := by kernel_rfl

theorem empty_pulls_once : loopEffects empty 4 = some (0,1,0,0,.complete) := by kernel_rfl
theorem all_consumed : loopEffects normal 17 = some (4,5,4,0,.complete) := by kernel_rfl
theorem done_job_needed : loopEffects normal 16 = none := by kernel_rfl
theorem abort_after_read : loopEffects abrupt 7 = some (1,2,2,1,.complete) := by kernel_rfl
theorem delegated_abort : loopEffects delegate 11 = some (1,2,2,1,.complete) := by kernel_rfl
theorem close_jobs_needed : loopEffects delegate 10 = none := by kernel_rfl
theorem wrong_count : loopEffects wrongCount = some (1,2,2,1,.assertion) := by kernel_rfl
theorem wrong_exception : loopEffects wrongType = some (1,2,2,1,.assertion) := by kernel_rfl

end JsProof.Test262.AsyncPost.Tests

#print axioms JsProof.Test262.AsyncPost.scriptJobs
#print axioms JsProof.Test262.AsyncPost.loopJobs
#print axioms JsProof.Test262.AsyncPost.script_run
#print axioms JsProof.Test262.AsyncPost.loop_pop
#print axioms JsProof.Test262.AsyncPost.loop_run
#print axioms JsProof.Test262.AsyncPost.script_iff
#print axioms JsProof.Test262.AsyncPost.loop_iff
#print axioms JsProof.Test262.AsyncPost.Enqueues
#print axioms JsProof.Test262.AsyncPost.fifo
#print axioms JsProof.Test262.AsyncPost.script_budget
#print axioms JsProof.Test262.AsyncPost.loop_budget
#print axioms JsProof.Test262.Async.Change
#print axioms JsProof.Test262.Async.Local
#print axioms JsProof.Test262.Async.Change.unchanged
#print axioms JsProof.Test262.Async.Change.refl
#print axioms JsProof.Test262.Async.jobs_append
#print axioms JsProof.Test262.Async.Change.trans
#print axioms JsProof.Test262.Async.Local.refl
#print axioms JsProof.Test262.Async.Local.trans
#print axioms JsProof.Test262.Async.Local.alloc
#print axioms JsProof.Test262.Async.Local.subscribe
#print axioms JsProof.Test262.Async.Local.settle
#print axioms JsProof.Test262.Async.Local.after_pop
#print axioms JsProof.Test262.Async.change_history
#print axioms JsProof.Test262.Async.notifications
#print axioms JsProof.Test262.Async.passed
#print axioms JsProof.Test262.Async.notifications_append
#print axioms JsProof.Test262.Async.passed_append
#print axioms JsProof.Test262.Async.no_failed_check
#print axioms JsProof.Test262.Async.Writes
#print axioms JsProof.Test262.Async.Writes.latest
#print axioms JsProof.Test262.Async.Writes.latest_append
#print axioms JsProof.Test262.Async.Runtime.read_after
#print axioms JsProof.Test262.Async.Runtime.unchanged
#print axioms JsProof.Test262.Async.Effects
#print axioms JsProof.Test262.Async.Segment
#print axioms JsProof.Test262.Async.Effects.refl
#print axioms JsProof.Test262.Async.Effects.trans
#print axioms JsProof.Test262.Async.Effects.drop
#print axioms JsProof.Test262.Async.Effects.observed
#print axioms JsProof.Test262.Async.Effects.no_erasure
#print axioms JsProof.Test262.Async.Effects.no_duplicate
#print axioms JsProof.Test262.Async.Segment.refl
#print axioms JsProof.Test262.Async.Segment.trans
#print axioms JsProof.Test262.Async.Segment.tasksOnly
#print axioms JsProof.Test262.Async.Segment.bindVar
#print axioms JsProof.Test262.Async.Segment.object
#print axioms JsProof.Test262.Async.Segment.report
#print axioms JsProof.Test262.Async.Segment.push
#print axioms JsProof.Test262.Async.Segment.check
#print axioms JsProof.Test262.Async.Segment.failure
#print axioms JsProof.Test262.Async.Segment.alloc
#print axioms JsProof.Test262.Async.bind_some
#print axioms JsProof.Test262.Async.Segment.settle
#print axioms JsProof.Test262.Async.Segment.subscribe
#print axioms JsProof.Test262.Async.Segment.fromStore
#print axioms JsProof.Test262.Async.Segment.fromEval
#print axioms JsProof.Test262.Async.Segment.fromEffect
#print axioms JsProof.Test262.Async.Segment.fromExecutor
#print axioms JsProof.Test262.Async.Segment.fromNew
#print axioms JsProof.Test262.Async.Segment.fromStart
#print axioms JsProof.Test262.Async.Segment.fromSegment
#print axioms JsProof.Test262.Async.Segment.fromSuspend
#print axioms JsProof.Test262.Async.Segment.fromFinish
#print axioms JsProof.Test262.Async.Segment.fromComplete
#print axioms JsProof.Test262.Async.Segment.fromExecute
#print axioms JsProof.Test262.Async.Segment.fromEnter
#print axioms JsProof.Test262.Async.Segment.fromResume
#print axioms JsProof.Test262.Async.Segment.fromHandle
#print axioms JsProof.Test262.Async.Segment.fromJob
#print axioms JsProof.Test262.Async.Segment.fromInvoke
#print axioms JsProof.Test262.Async.Segment.fromChain
#print axioms JsProof.Test262.Async.Segment.fromScript
#print axioms JsProof.Test262.Async.job_effects
#print axioms JsProof.Test262.Async.job_promises
#print axioms JsProof.Test262.Async.Quiesces.frame
#print axioms JsProof.Test262.Async.Quiesces.settled
#print axioms JsProof.Test262.Async.Quiesces.subscribers
#print axioms JsProof.Test262.Async.GoodEvents
#print axioms JsProof.Test262.Async.Effects.good
#print axioms JsProof.Test262.Async.Executes.events
#print axioms JsProof.Test262.Async.Program.postcondition
#print axioms JsProof.Test262.Async.failed_check_sticks
#print axioms JsProof.Test262.Async.duplicate_sticks
#print axioms JsProof.Test262.AsyncGen.tally
#print axioms JsProof.Test262.AsyncGen.pulls
#print axioms JsProof.Test262.AsyncGen.fetched
#print axioms JsProof.Test262.AsyncGen.tally_append
#print axioms JsProof.Test262.AsyncGen.pulls_append
#print axioms JsProof.Test262.AsyncGen.fetched_append
#print axioms JsProof.Test262.AsyncGen.Record
#print axioms JsProof.Test262.AsyncGen.World.record
#print axioms JsProof.Test262.AsyncGen.Delta
#print axioms JsProof.Test262.AsyncGen.Block
#print axioms JsProof.Test262.AsyncGen.Segment
#print axioms JsProof.Test262.AsyncGen.Delta.refl
#print axioms JsProof.Test262.AsyncGen.Delta.trans
#print axioms JsProof.Test262.AsyncGen.Block.trans
#print axioms JsProof.Test262.AsyncGen.Block.thenPull
#print axioms JsProof.Test262.AsyncGen.Block.counted
#print axioms JsProof.Test262.AsyncGen.Segment.refl
#print axioms JsProof.Test262.AsyncGen.Segment.alloc
#print axioms JsProof.Test262.AsyncGen.Segment.push
#print axioms JsProof.Test262.AsyncGen.Segment.pulled
#print axioms JsProof.Test262.AsyncGen.Segment.newObject
#print axioms JsProof.Test262.AsyncGen.Segment.result
#print axioms JsProof.Test262.AsyncGen.Segment.iterResult
#print axioms JsProof.Test262.AsyncGen.Segment.fault
#print axioms JsProof.Test262.AsyncGen.Segment.check
#print axioms JsProof.Test262.AsyncGen.Segment.report
#print axioms JsProof.Test262.AsyncGen.Segment.settle
#print axioms JsProof.Test262.AsyncGen.Segment.subscribe
#print axioms JsProof.Test262.AsyncGen.Segment.reject
#print axioms JsProof.Test262.AsyncGen.Segment.wrap
#print axioms JsProof.Test262.AsyncGen.settle_object
#print axioms JsProof.Test262.AsyncGen.Segment.adapterPull
#print axioms JsProof.Test262.AsyncGen.Segment.pull
#print axioms JsProof.Test262.AsyncGen.Segment.publish
#print axioms JsProof.Test262.AsyncGen.Segment.closeArray
#print axioms JsProof.Test262.AsyncGen.Segment.closeDelegate
#print axioms JsProof.Test262.AsyncGen.Segment.close
#print axioms JsProof.Test262.AsyncGen.Segment.returnValue
#print axioms JsProof.Test262.AsyncGen.Segment.adapterClosed
#print axioms JsProof.Test262.AsyncGen.Segment.reply
#print axioms JsProof.Test262.AsyncGen.Segment.drainRequests
#print axioms JsProof.Test262.AsyncGen.Segment.finish
#print axioms JsProof.Test262.AsyncGen.Segment.firstRequest
#print axioms JsProof.Test262.AsyncGen.Segment.fromLaunch
#print axioms JsProof.Test262.AsyncGen.Segment.fromChecks
#print axioms JsProof.Test262.AsyncGen.Segment.fromConsume
#print axioms JsProof.Test262.AsyncGen.Segment.fromObserverCheck
#print axioms JsProof.Test262.AsyncGen.Segment.fromObserve
#print axioms JsProof.Test262.AsyncGen.Segment.fromJob
#print axioms JsProof.Test262.AsyncGen.job_effects
#print axioms JsProof.Test262.AsyncGen.job_promises
#print axioms JsProof.Test262.AsyncGen.Quiesces.frame
#print axioms JsProof.Test262.AsyncGen.Quiesces.count
#print axioms JsProof.Test262.AsyncGen.Quiesces.settled
#print axioms JsProof.Test262.AsyncGen.Quiesces.subscribers
#print axioms JsProof.Test262.AsyncGen.Measured
#print axioms JsProof.Test262.AsyncGen.empty_counts
#print axioms JsProof.Test262.AsyncGen.measured
#print axioms JsProof.Test262.AsyncGen.Program.measured_run
#print axioms JsProof.Test262.AsyncGen.Measured.read_count
#print axioms JsProof.Test262.AsyncGen.Measured.leftover
#print axioms JsProof.Test262.AsyncGen.Measured.exhausted
#print axioms JsProof.Test262.AsyncGen.host_events
#print axioms JsProof.Test262.AsyncGen.good_events
#print axioms JsProof.Test262.AsyncGen.Program.postcondition
#print axioms JsProof.Test262.AsyncGen.clear_before
#print axioms JsProof.Test262.AsyncGen.observed_true
#print axioms JsProof.Test262.AsyncGen.count_observed
#print axioms JsProof.Test262.AsyncGen.rejection_observed
#print axioms JsProof.Test262.AsyncGen.inspect_count
#print axioms JsProof.Test262.AsyncGen.inspect_rejection
#print axioms JsProof.Test262.AsyncGen.checks
#print axioms JsProof.Test262.AsyncGen.observeCheck
#print axioms JsProof.Test262.AsyncPost.Tests.writes
#print axioms JsProof.Test262.AsyncPost.Tests.last_callback_needed
#print axioms JsProof.Test262.AsyncPost.Tests.pending_is_not_success
#print axioms JsProof.Test262.AsyncPost.Tests.host_twice
#print axioms JsProof.Test262.AsyncPost.Tests.caught_failure
#print axioms JsProof.Test262.AsyncPost.Tests.empty_pulls_once
#print axioms JsProof.Test262.AsyncPost.Tests.all_consumed
#print axioms JsProof.Test262.AsyncPost.Tests.done_job_needed
#print axioms JsProof.Test262.AsyncPost.Tests.abort_after_read
#print axioms JsProof.Test262.AsyncPost.Tests.delegated_abort
#print axioms JsProof.Test262.AsyncPost.Tests.close_jobs_needed
#print axioms JsProof.Test262.AsyncPost.Tests.wrong_count
#print axioms JsProof.Test262.AsyncPost.Tests.wrong_exception
