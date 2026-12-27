import Test262Reflexivity
import Test262AsyncThenable
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncThenable.Tests

private def verdict (helpers : Bool) (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse helpers input | return "unsupported"
  let some s := f.run | return "blocked"
  if f.complete s then return "passed"
  if !s.world.tasks.queue.isEmpty then return "unfinished"
  let notices := s.world.host.reports
  if notices.isEmpty then
    if !s.world.tasks.unhandled.isEmpty && !s.world.host.checks then return "unhandled"
    if let some (.pending _) := s.world.tasks.lookup 0 then return "pending"
  if notices.length == 2 && notices.tail == [Async.undef] && notices.head? != some Async.undef then return "double"
  if notices == [Async.undef] then
    if !s.quiet then return "nonquiescent"
    if let some (.settled (.rejected (.scalar .undef))) := s.world.tasks.lookup 0 then return "masked"
  if notices.length == 1 && notices != [Async.undef] then return "failed"
  return "inconclusive"

private def src_settleThenReject := "let thenable={then(resolve,reject){resolve(7);reject(1);}};\nPromise.race([thenable]).then(x=>{assert.sameValue(x,7);}).then($DONE,$DONE);"
theorem settleThenReject : verdict false src_settleThenReject = "passed" := by kernel_rfl

private def src_lateThrow := "let thenable={then(resolve,reject){resolve(7);throw 2;}};\nPromise.race([thenable]).then(x=>{assert.sameValue(x,7);}).then($DONE,$DONE);"
theorem lateThrow : verdict false src_lateThrow = "passed" := by kernel_rfl

private def src_throwFirst := "let thenable={then(resolve,reject){throw 2;}};\nPromise.race([thenable]).then(()=>{$DONE();},()=>{$DONE(\"failure\");});"
theorem throwFirst : verdict false src_throwFirst = "failed" := by kernel_rfl

private def src_pendingResolution := "let thenableValue={then(resolve){resolve(7);}};let thenable={then(resolve,reject){resolve(thenableValue);reject(8);}};\nPromise.race([thenable]).then(x=>{assert.sameValue(x,7);}).then($DONE,$DONE);"
theorem pendingResolution : verdict false src_pendingResolution = "passed" := by kernel_rfl

private def src_pendingThrow := "let thenableValue={then(resolve){resolve(7);}};let thenable={then(resolve,reject){resolve(thenableValue);throw 8;}};\nPromise.race([thenable]).then(x=>{assert.sameValue(x,7);}).then($DONE,$DONE);"
theorem pendingThrow : verdict false src_pendingThrow = "passed" := by kernel_rfl

private def src_throwingLookup := "var value={};var poisonedThen=Object.defineProperty({},\"then\",{get:function(){throw value;}});let thenable={then(resolve,reject){resolve(poisonedThen);reject(12);}};Promise.race([thenable]).then(()=>{$DONE(\"bad\");},x=>{assert.sameValue(x,value);$DONE();});"
theorem throwingLookup : verdict false src_throwingLookup = "passed" := by kernel_rfl

private def src_throwingLookupWrong := "var value={};var poisonedThen=Object.defineProperty({},\"then\",{get:function(){throw value;}});let thenable={then(resolve,reject){resolve(poisonedThen);reject(12);}};Promise.race([thenable]).then(()=>{$DONE(\"bad\");},x=>{assert.sameValue(x,12);$DONE();});"
theorem throwingLookupWrong : verdict false src_throwingLookupWrong = "unhandled" := by kernel_rfl

private def src_retainedIncrement := "let callCount=0;let thenable={then(resolve,reject){resolve(7);callCount++;reject(8);callCount++;}};\nPromise.race([thenable]).then(x=>{assert.sameValue(callCount,2);}).then($DONE,$DONE);"
theorem retainedIncrement : verdict false src_retainedIncrement = "passed" := by kernel_rfl

private def src_laterPair := "let thenable={then(resolve,reject){new Promise(resolve=>resolve()).then(()=>{resolve(7);reject(8);});}};\nPromise.race([thenable]).then(x=>{assert.sameValue(x,7);}).then($DONE,$DONE);"
theorem laterPair : verdict false src_laterPair = "passed" := by kernel_rfl

private def src_arrayPosition := "let thenable={then(resolve,reject){new Promise(resolve=>resolve()).then(()=>{resolve(7);reject(8);});}};let resolver={then(resolve){resolve(9);}};\nPromise.all([thenable,resolver]).then(x=>{assert.sameValue(x[0],7);assert.sameValue(x[1],9);}).then($DONE,$DONE);"
theorem arrayPosition : verdict false src_arrayPosition = "passed" := by kernel_rfl

private def src_completionPosition := "let thenable={then(resolve,reject){new Promise(resolve=>resolve()).then(()=>{resolve(7);reject(8);});}};let resolver={then(resolve){resolve(9);}};\nPromise.all([thenable,resolver]).then(x=>{assert.sameValue(x[0],9);assert.sameValue(x[1],9);}).then($DONE,$DONE);"
theorem completionPosition : verdict false src_completionPosition = "failed" := by kernel_rfl

private def src_earliestWins := "let thenable={then(resolve,reject){new Promise(resolve=>resolve()).then(()=>{resolve(7);reject(8);});}};let resolver={then(resolve){resolve(9);}};\nPromise.race([thenable,resolver]).then(x=>{assert.sameValue(x,9);}).then($DONE,$DONE);"
theorem earliestWins : verdict false src_earliestWins = "passed" := by kernel_rfl

private def src_firstPositionLoses := "let thenable={then(resolve,reject){new Promise(resolve=>resolve()).then(()=>{resolve(7);reject(8);});}};let resolver={then(resolve){resolve(9);}};\nPromise.any([thenable,resolver]).then(x=>{assert.sameValue(x,7);}).then($DONE,$DONE);"
theorem firstPositionLoses : verdict false src_firstPositionLoses = "failed" := by kernel_rfl

private def src_duplicate := "let thenable={then(resolve,reject){new Promise(resolve=>resolve()).then(()=>{resolve(7);reject(8);});}};let resolver={then(resolve){resolve(9);}};\nPromise.all([thenable,thenable]).then(x=>{assert.sameValue(x[0],7);assert.sameValue(x[1],7);}).then($DONE,$DONE);"
theorem duplicate : verdict false src_duplicate = "passed" := by kernel_rfl

private def src_siblingBeforeInspect := "let callCount=0;let thenable={then(resolve){resolve(7);}};let resolver={then(resolve){new Promise(resolve=>resolve()).then(()=>{callCount++;resolve(9);});}};\nPromise.race([thenable,resolver]).then(x=>{assert.sameValue(callCount,1);}).then($DONE,$DONE);"
theorem siblingBeforeInspect : verdict false src_siblingBeforeInspect = "passed" := by kernel_rfl

private def src_withoutProgress := "let thenable={then(resolve,reject){}};\nPromise.race([thenable]).then(()=>{$DONE();},()=>{$DONE(\"failure\");});"
theorem withoutProgress : verdict false src_withoutProgress = "pending" := by kernel_rfl

private def src_winnerAndPending := "let thenable={then(resolve,reject){new Promise(resolve=>resolve()).then(()=>{resolve(7);reject(8);});}};let resolver={then(resolve){}};\nPromise.race([thenable,resolver]).then(()=>{$DONE();},()=>{$DONE(\"failure\");});"
theorem winnerAndPending : verdict false src_winnerAndPending = "nonquiescent" := by kernel_rfl

private def src_unhandledChild := "let thenable={then(resolve){resolve(7);}};\nPromise.race([thenable]).then(x=>{assert.sameValue(x,8);$DONE();},()=>{$DONE('bad');});"
theorem unhandledChild : verdict false src_unhandledChild = "unhandled" := by kernel_rfl

private def src_doubleDone := "let thenable={then(_,reject){reject(3);}};\nPromise.race([thenable]).then(x=>{assert.sameValue(x,7);},()=>{$DONE(\"bad\");}).then($DONE,$DONE);"
theorem doubleDone : verdict false src_doubleDone = "double" := by kernel_rfl

private def src_maskedRejection := "let thenable={then(resolve,reject){reject();}};\nPromise.race([thenable]).then(x=>{assert.sameValue(x,7);}).then($DONE,$DONE);"
theorem maskedRejection : verdict false src_maskedRejection = "masked" := by kernel_rfl

private def src_wrongExpected := "let thenable={then(resolve,reject){resolve(9);}};\nPromise.race([thenable]).then(x=>{assert.sameValue(x,7);}).then($DONE,$DONE);"
theorem wrongExpected : verdict false src_wrongExpected = "failed" := by kernel_rfl

private def src_strictWrong := "let thenable={then(resolve){resolve(7);}};\nPromise.race([thenable]).then(x=>{if(x!==9){$DONE(\"bad\");return;}$DONE();},()=>{$DONE(\"other\");});"
theorem strictWrong : verdict false src_strictWrong = "failed" := by kernel_rfl

private def src_preservedPush := "let sequence=[1];let thenable={then(resolve,reject){sequence.push(3);resolve(7);reject(6);sequence.push(4);}};sequence.push(2);Promise.race([thenable]).then(x=>{checkSequence(sequence);assert.sameValue(x,7);}).then($DONE,$DONE);"
theorem preservedPush : verdict true src_preservedPush = "passed" := by kernel_rfl

private def src_wrongOrder := "let sequence=[1];let thenable={then(resolve,reject){sequence.push(3);resolve(7);reject(6);sequence.push(3);}};sequence.push(2);Promise.race([thenable]).then(x=>{checkSequence(sequence);assert.sameValue(x,7);}).then($DONE,$DONE);"
theorem wrongOrder : verdict true src_wrongOrder = "failed" := by kernel_rfl

private def src_absentHelper := "let sequence=[1];let thenable={then(resolve,reject){sequence.push(3);resolve(7);reject(6);sequence.push(4);}};sequence.push(2);Promise.race([thenable]).then(x=>{checkSequence(sequence);assert.sameValue(x,7);}).then($DONE,$DONE);"
theorem absentHelper : verdict false src_absentHelper = "unsupported" := by kernel_rfl

private def src_helperOnly := "let thenable={then(resolve,reject){resolve(7);}};\nPromise.race([thenable]).then(x=>{assert.sameValue(x,7);}).then($DONE,$DONE);"
theorem helperOnly : verdict true src_helperOnly = "unsupported" := by kernel_rfl

private def src_presentUndefined := "let thenable={then(resolve,reject){reject();}};Promise.allSettled([thenable]).then(x=>{checkSettledPromises(x,[{status:\"rejected\",reason:undefined}]);}).then($DONE,$DONE);"
theorem presentUndefined : verdict true src_presentUndefined = "passed" := by kernel_rfl

private def src_absentUndefined := "let thenable={then(resolve,reject){reject();}};Promise.allSettled([thenable]).then(x=>{checkSettledPromises(x,[{status:\"fulfilled\",value:undefined}]);}).then($DONE,$DONE);"
theorem absentUndefined : verdict true src_absentUndefined = "failed" := by kernel_rfl

private def src_unboundResolve := "let thenable={then(_,reject){resolve(7);}};\nPromise.race([thenable]).then(x=>{assert.sameValue(x,7);}).then($DONE,$DONE);"
theorem unboundResolve : verdict false src_unboundResolve = "unsupported" := by kernel_rfl

private def src_unboundReject := "let thenable={then(resolve){reject(1);}};\nPromise.race([thenable]).then(x=>{assert.sameValue(x,7);}).then($DONE,$DONE);"
theorem unboundReject : verdict false src_unboundReject = "unsupported" := by kernel_rfl

private def src_emptyArrowShadow := "let thenable={then(resolve,reject){new Promise(resolve=>resolve()).then(resolve=>{resolve(7);reject(8);});}};\nPromise.race([thenable]).then(x=>{assert.sameValue(x,7);}).then($DONE,$DONE);"
theorem emptyArrowShadow : verdict false src_emptyArrowShadow = "unsupported" := by kernel_rfl

private def src_executorShadow := "let thenable={then(resolve,reject){new Promise(x=>resolve()).then(()=>{resolve(7);reject(8);});}};\nPromise.race([thenable]).then(x=>{assert.sameValue(x,7);}).then($DONE,$DONE);"
theorem executorShadow : verdict false src_executorShadow = "unsupported" := by kernel_rfl

private def src_wrongArrow := "let thenable={then(resolve,reject){new Promise(resolve=>resolve()).then(()\n=>{resolve(7);reject(8);});}};\nPromise.race([thenable]).then(x=>{assert.sameValue(x,7);}).then($DONE,$DONE);"
theorem wrongArrow : verdict false src_wrongArrow = "unsupported" := by kernel_rfl

private def src_returnBreak := "let thenable={then(resolve,reject){return\nnew Promise(resolve=>resolve()).then(()=>{resolve(7);reject(8);});}};\nPromise.race([thenable]).then(x=>{assert.sameValue(x,7);}).then($DONE,$DONE);"
theorem returnBreak : verdict false src_returnBreak = "unsupported" := by kernel_rfl

private def src_throwBreak := "let thenable={then(resolve,reject){throw\n2;}};\nPromise.race([thenable]).then(()=>{$DONE();},()=>{$DONE(\"failure\");});"
theorem throwBreak : verdict false src_throwBreak = "unsupported" := by kernel_rfl

private def src_postfixBreak := "let callCount=0;let thenable={then(resolve,reject){callCount\n++;resolve(7);}};\nPromise.race([thenable]).then(x=>{assert.sameValue(x,7);}).then($DONE,$DONE);"
theorem postfixBreak : verdict false src_postfixBreak = "unsupported" := by kernel_rfl

private def src_coalescedOp := "let thenable={then(resolve,reject){resolve(7);}};\nPromise.race([thenable]).then(x=>{if(x! ==7){$DONE(\"bad\");return;}}).then($DONE,$DONE);"
theorem coalescedOp : verdict false src_coalescedOp = "unsupported" := by kernel_rfl

private def src_redeclare := "let thenable={};let thenable={then(resolve,reject){resolve();}};\nPromise.race([thenable]).then(()=>{$DONE();},()=>{$DONE(\"failure\");});"
theorem redeclare : verdict false src_redeclare = "unsupported" := by kernel_rfl

private def src_innerGlobal := "let value={};let thenable={then(resolve,reject){resolve(value);}};\nPromise.race([thenable]).then(value=>{assert.sameValue(value,value);}).then($DONE,$DONE);"
theorem innerGlobal : verdict false src_innerGlobal = "unsupported" := by kernel_rfl

private def src_referSelf := "let thenable={then(resolve,reject){resolve(thenable);}};\nPromise.race([thenable]).then(()=>{$DONE();},()=>{$DONE(\"failure\");});"
theorem referSelf : verdict false src_referSelf = "unsupported" := by kernel_rfl

private def src_earlyReference := "let thenable={then(resolve,reject){resolve(value);}};\nPromise.race([thenable]).then(()=>{$DONE();},()=>{$DONE(\"failure\");});let value={};"
theorem earlyReference : verdict false src_earlyReference = "unsupported" := by kernel_rfl

private def src_unsupportedScript := "let thenable={then(resolve,reject){resolve();}};\nPromise.race([thenable]).then(()=>{$DONE();},()=>{$DONE(\"failure\");});$DONE();"
theorem unsupportedScript : verdict false src_unsupportedScript = "unsupported" := by kernel_rfl

private def src_fakeFailure := "let thenable={then(resolve,reject){resolve();}};\nPromise.race([thenable]).then(()=>{$DONE();},()=>{$DONE(\"\");});"
theorem fakeFailure : verdict false src_fakeFailure = "unsupported" := by kernel_rfl

private def src_missingCounter := "let thenable={then(resolve,reject){callCount++;resolve();}};\nPromise.race([thenable]).then(()=>{$DONE();},()=>{$DONE(\"failure\");});"
theorem missingCounter : verdict false src_missingCounter = "unsupported" := by kernel_rfl

private def src_wrongScope := "let Promise={};let thenable={then(resolve,reject){resolve();}};\nPromise.race([thenable]).then(()=>{$DONE();},()=>{$DONE(\"failure\");});"
theorem wrongScope : verdict false src_wrongScope = "unsupported" := by kernel_rfl

private def src_arrayHole := "let thenable={then(resolve,reject){resolve();}};\nPromise.race([,thenable]).then(()=>{$DONE();},()=>{$DONE(\"failure\");});"
theorem arrayHole : verdict false src_arrayHole = "unsupported" := by kernel_rfl

private def src_lateCount := "let callCount=0;\nlet thenableValue={then(resolve){new Promise(resolve=>resolve()).then(()=>{callCount++;resolve(8);});}};\nlet resolver={then(resolve){resolve(7);}};\nlet rejector={then(resolve){new Promise(resolve=>resolve()).then(()=>resolve(thenableValue));}};\nPromise.race([resolver,rejector]).then(x=>{assert.sameValue(x,7);assert.sameValue(callCount,0);}).then($DONE,$DONE);"
theorem lateCount : verdict false src_lateCount = "passed" := by kernel_rfl

private def src_lateCountWrong := "let callCount=0;\nlet thenableValue={then(resolve){new Promise(resolve=>resolve()).then(()=>{callCount++;resolve(8);});}};\nlet resolver={then(resolve){resolve(7);}};\nlet rejector={then(resolve){new Promise(resolve=>resolve()).then(()=>resolve(thenableValue));}};\nPromise.race([resolver,rejector]).then(x=>{assert.sameValue(x,7);assert.sameValue(callCount,1);}).then($DONE,$DONE);"
theorem lateCountWrong : verdict false src_lateCountWrong = "failed" := by kernel_rfl

-- The race observer runs while a second thenable still has work to do.
-- $DONE may itself precede the final nested reaction and element job.
private def lateEffects : Option (Nat × Nat × Nat × Nat) := do
  let .ok ts := lexAll src_lateCount | none
  let f ← parse false ts
  let t ← f.run
  let o ← t.sample
  return (o.count,o.rows.length,t.count,t.rows.length)

theorem sampleBeforeFinal : lateEffects = some (0,1,1,2) := by kernel_rfl

end JsProof.Test262.AsyncThenable.Tests

#print axioms JsProof.Test262.AsyncThenable.Action
#print axioms JsProof.Test262.AsyncThenable.Body
#print axioms JsProof.Test262.AsyncThenable.Property
#print axioms JsProof.Test262.AsyncThenable.Decl
#print axioms JsProof.Test262.AsyncThenable.Decl.value
#print axioms JsProof.Test262.AsyncThenable.Property.descriptor
#print axioms JsProof.Test262.AsyncThenable.Field
#print axioms JsProof.Test262.AsyncThenable.Focus
#print axioms JsProof.Test262.AsyncThenable.Check
#print axioms JsProof.Test262.AsyncThenable.Check.needsHelper
#print axioms JsProof.Test262.AsyncThenable.Client
#print axioms JsProof.Test262.AsyncThenable.File
#print axioms JsProof.Test262.AsyncThenable.File.helper
#print axioms JsProof.Test262.AsyncThenable.File.body
#print axioms JsProof.Test262.AsyncThenable.File.base
#print axioms JsProof.Test262.AsyncThenable.Callback
#print axioms JsProof.Test262.AsyncThenable.Rows
#print axioms JsProof.Test262.AsyncThenable.Sample
#print axioms JsProof.Test262.AsyncThenable.Event
#print axioms JsProof.Test262.AsyncThenable.State
#print axioms JsProof.Test262.AsyncThenable.State.log
#print axioms JsProof.Test262.AsyncThenable.State.replace
#print axioms JsProof.Test262.AsyncThenable.aggregateCap
#print axioms JsProof.Test262.AsyncThenable.aggregateError
#print axioms JsProof.Test262.AsyncThenable.arrayValue
#print axioms JsProof.Test262.AsyncThenable.failure
#print axioms JsProof.Test262.AsyncThenable.distinct
#print axioms JsProof.Test262.AsyncThenable.State.attempt
#print axioms JsProof.Test262.AsyncThenable.State.request
#print axioms JsProof.Test262.AsyncThenable.State.push
#print axioms JsProof.Test262.AsyncThenable.action
#print axioms JsProof.Test262.AsyncThenable.commands
#print axioms JsProof.Test262.AsyncThenable.commands_append
#print axioms JsProof.Test262.AsyncThenable.State.claimed
#print axioms JsProof.Test262.AsyncThenable.State.ignored
#print axioms JsProof.Test262.AsyncThenable.State.once
#print axioms JsProof.Test262.AsyncThenable.State.nested_pending
#print axioms JsProof.Test262.AsyncThenable.reaction
#print axioms JsProof.Test262.AsyncThenable.State.listen
#print axioms JsProof.Test262.AsyncThenable.State.dispatch
#print axioms JsProof.Test262.AsyncThenable.State.executor
#print axioms JsProof.Test262.AsyncThenable.enter
#print axioms JsProof.Test262.AsyncThenable.resume
#print axioms JsProof.Test262.AsyncThenable.fresh_inner
#print axioms JsProof.Test262.AsyncThenable.deferred_capture
#print axioms JsProof.Test262.AsyncThenable.File.initial
#print axioms JsProof.Test262.AsyncThenable.File.setup
#print axioms JsProof.Test262.AsyncThenable.State.allocate
#print axioms JsProof.Test262.AsyncThenable.enqueue
#print axioms JsProof.Test262.AsyncThenable.register
#print axioms JsProof.Test262.AsyncThenable.State.observe
#print axioms JsProof.Test262.AsyncThenable.File.start
#print axioms JsProof.Test262.AsyncThenable.Registered
#print axioms JsProof.Test262.AsyncThenable.register_iff
#print axioms JsProof.Test262.AsyncThenable.State.receive
#print axioms JsProof.Test262.AsyncThenable.completeRows
#print axioms JsProof.Test262.AsyncThenable.target
#print axioms JsProof.Test262.AsyncThenable.State.propose
#print axioms JsProof.Test262.AsyncThenable.element
#print axioms JsProof.Test262.AsyncThenable.element_at
#print axioms JsProof.Test262.AsyncThenable.already_won
#print axioms JsProof.Test262.AsyncThenable.statusText
#print axioms JsProof.Test262.AsyncThenable.Settlement
#print axioms JsProof.Test262.AsyncThenable.settlement
#print axioms JsProof.Test262.AsyncThenable.Settlement.read
#print axioms JsProof.Test262.AsyncThenable.Settlement.matches
#print axioms JsProof.Test262.AsyncThenable.settled_matches
#print axioms JsProof.Test262.AsyncThenable.Sample.read
#print axioms JsProof.Test262.AsyncThenable.Check.evaluate
#print axioms JsProof.Test262.AsyncThenable.helper_singleton
#print axioms JsProof.Test262.AsyncThenable.missing_is_not_undefined
#print axioms JsProof.Test262.AsyncThenable.Decision
#print axioms JsProof.Test262.AsyncThenable.Check.failed
#print axioms JsProof.Test262.AsyncThenable.Check.failed_ne
#print axioms JsProof.Test262.AsyncThenable.verify
#print axioms JsProof.Test262.AsyncThenable.verify_iff
#print axioms JsProof.Test262.AsyncThenable.File.decide
#print axioms JsProof.Test262.AsyncThenable.File.decide_iff
#print axioms JsProof.Test262.AsyncThenable.State.sampleNow
#print axioms JsProof.Test262.AsyncThenable.State.snapshot
#print axioms JsProof.Test262.AsyncThenable.State.report
#print axioms JsProof.Test262.AsyncThenable.State.check
#print axioms JsProof.Test262.AsyncThenable.publish
#print axioms JsProof.Test262.AsyncThenable.inspect
#print axioms JsProof.Test262.AsyncThenable.report
#print axioms JsProof.Test262.AsyncThenable.react
#print axioms JsProof.Test262.AsyncThenable.Work
#print axioms JsProof.Test262.AsyncThenable.decode
#print axioms JsProof.Test262.AsyncThenable.perform
#print axioms JsProof.Test262.AsyncThenable.handle
#print axioms JsProof.Test262.AsyncThenable.pop
#print axioms JsProof.Test262.AsyncThenable.File.engine
#print axioms JsProof.Test262.AsyncThenable.File.limit
#print axioms JsProof.Test262.AsyncThenable.File.run
#print axioms JsProof.Test262.AsyncThenable.File.Execution
#print axioms JsProof.Test262.AsyncThenable.File.run_iff
#print axioms JsProof.Test262.AsyncThenable.File.Execution.unique
#print axioms JsProof.Test262.AsyncThenable.State.quiet
#print axioms JsProof.Test262.AsyncThenable.matchesNow
#print axioms JsProof.Test262.AsyncThenable.File.complete
#print axioms JsProof.Test262.AsyncThenable.File.Success
#print axioms JsProof.Test262.AsyncThenable.File.check
#print axioms JsProof.Test262.AsyncThenable.File.check_iff
#print axioms JsProof.Test262.AsyncThenable.increments
#print axioms JsProof.Test262.AsyncThenable.items
#print axioms JsProof.Test262.AsyncThenable.samples
#print axioms JsProof.Test262.AsyncThenable.increments_append
#print axioms JsProof.Test262.AsyncThenable.items_append
#print axioms JsProof.Test262.AsyncThenable.samples_append
#print axioms JsProof.Test262.AsyncThenable.Account
#print axioms JsProof.Test262.AsyncThenable.State.account
#print axioms JsProof.Test262.AsyncThenable.Located
#print axioms JsProof.Test262.AsyncThenable.Located.empty
#print axioms JsProof.Test262.AsyncThenable.Located.append
#print axioms JsProof.Test262.AsyncThenable.Growth
#print axioms JsProof.Test262.AsyncThenable.Growth.refl
#print axioms JsProof.Test262.AsyncThenable.Growth.trans
#print axioms JsProof.Test262.AsyncThenable.Step
#print axioms JsProof.Test262.AsyncThenable.Step.refl
#print axioms JsProof.Test262.AsyncThenable.Step.trans
#print axioms JsProof.Test262.AsyncThenable.Step.note
#print axioms JsProof.Test262.AsyncThenable.Step.inc
#print axioms JsProof.Test262.AsyncThenable.Step.receive
#print axioms JsProof.Test262.AsyncThenable.Step.snapshot
#print axioms JsProof.Test262.AsyncThenable.Step.replace
#print axioms JsProof.Test262.AsyncThenable.Step.allocate
#print axioms JsProof.Test262.AsyncThenable.Step.executor
#print axioms JsProof.Test262.AsyncThenable.Step.dispatch
#print axioms JsProof.Test262.AsyncThenable.Step.report
#print axioms JsProof.Test262.AsyncThenable.Step.check
#print axioms JsProof.Test262.AsyncThenable.Step.attempt
#print axioms JsProof.Test262.AsyncThenable.Step.request
#print axioms JsProof.Test262.AsyncThenable.Step.push
#print axioms JsProof.Test262.AsyncThenable.Step.action
#print axioms JsProof.Test262.AsyncThenable.Step.commands
#print axioms JsProof.Test262.AsyncThenable.Step.listen
#print axioms JsProof.Test262.AsyncThenable.Step.enter
#print axioms JsProof.Test262.AsyncThenable.Step.resume
#print axioms JsProof.Test262.AsyncThenable.Step.enqueue
#print axioms JsProof.Test262.AsyncThenable.Step.register
#print axioms JsProof.Test262.AsyncThenable.Step.observe
#print axioms JsProof.Test262.AsyncThenable.Step.setup
#print axioms JsProof.Test262.AsyncThenable.Step.start
#print axioms JsProof.Test262.AsyncThenable.Step.propose
#print axioms JsProof.Test262.AsyncThenable.Step.element
#print axioms JsProof.Test262.AsyncThenable.Step.publish
#print axioms JsProof.Test262.AsyncThenable.Step.inspect
#print axioms JsProof.Test262.AsyncThenable.Step.hostJob
#print axioms JsProof.Test262.AsyncThenable.Step.react
#print axioms JsProof.Test262.AsyncThenable.Step.perform
#print axioms JsProof.Test262.AsyncThenable.Step.handle
#print axioms JsProof.Test262.AsyncThenable.job_effects
#print axioms JsProof.Test262.AsyncThenable.job_account
#print axioms JsProof.Test262.AsyncThenable.job_promises
#print axioms JsProof.Test262.AsyncThenable.settled
#print axioms JsProof.Test262.AsyncThenable.fifo
#print axioms JsProof.Test262.AsyncThenable.later_ignored
#print axioms JsProof.Test262.AsyncThenable.File.Execution.effects
#print axioms JsProof.Test262.AsyncThenable.File.Execution.measured
#print axioms JsProof.Test262.AsyncThenable.File.Execution.journal
#print axioms JsProof.Test262.AsyncThenable.File.Execution.account
#print axioms JsProof.Test262.AsyncThenable.Sample.At
#print axioms JsProof.Test262.AsyncThenable.File.Execution.cut
#print axioms JsProof.Test262.AsyncThenable.empty_list
#print axioms JsProof.Test262.AsyncThenable.every
#print axioms JsProof.Test262.AsyncThenable.State.Idle
#print axioms JsProof.Test262.AsyncThenable.State.idle
#print axioms JsProof.Test262.AsyncThenable.File.Observed
#print axioms JsProof.Test262.AsyncThenable.File.observed
#print axioms JsProof.Test262.AsyncThenable.File.Post
#print axioms JsProof.Test262.AsyncThenable.File.Success.post
#print axioms JsProof.Test262.AsyncThenable.Tokens
#print axioms JsProof.Test262.AsyncThenable.Reader
#print axioms JsProof.Test262.AsyncThenable.extra
#print axioms JsProof.Test262.AsyncThenable.scan
#print axioms JsProof.Test262.AsyncThenable.lexAll
#print axioms JsProof.Test262.AsyncThenable.Scanned
#print axioms JsProof.Test262.AsyncThenable.scan_sound
#print axioms JsProof.Test262.AsyncThenable.Scope
#print axioms JsProof.Test262.AsyncThenable.Scope.find
#print axioms JsProof.Test262.AsyncThenable.Scope.fresh
#print axioms JsProof.Test262.AsyncThenable.Scope.declare
#print axioms JsProof.Test262.AsyncThenable.word
#print axioms JsProof.Test262.AsyncThenable.value
#print axioms JsProof.Test262.AsyncThenable.arrow
#print axioms JsProof.Test262.AsyncThenable.names
#print axioms JsProof.Test262.AsyncThenable.Form
#print axioms JsProof.Test262.AsyncThenable.closure
#print axioms JsProof.Test262.AsyncThenable.Roles
#print axioms JsProof.Test262.AsyncThenable.roles
#print axioms JsProof.Test262.AsyncThenable.arguments
#print axioms JsProof.Test262.AsyncThenable.invocation
#print axioms JsProof.Test262.AsyncThenable.readAction
#print axioms JsProof.Test262.AsyncThenable.statements
#print axioms JsProof.Test262.AsyncThenable.script
#print axioms JsProof.Test262.AsyncThenable.resolvesOnce
#print axioms JsProof.Test262.AsyncThenable.laterBody
#print axioms JsProof.Test262.AsyncThenable.readBody
#print axioms JsProof.Test262.AsyncThenable.property
#print axioms JsProof.Test262.AsyncThenable.poison
#print axioms JsProof.Test262.AsyncThenable.declaration
#print axioms JsProof.Test262.AsyncThenable.declarations
#print axioms JsProof.Test262.AsyncThenable.pushed
#print axioms JsProof.Test262.AsyncThenable.inputs
#print axioms JsProof.Test262.AsyncThenable.Prefix
#print axioms JsProof.Test262.AsyncThenable.Prefix.finish
#print axioms JsProof.Test262.AsyncThenable.prefixCall
#print axioms JsProof.Test262.AsyncThenable.inputs_nonempty
#print axioms JsProof.Test262.AsyncThenable.field
#print axioms JsProof.Test262.AsyncThenable.index
#print axioms JsProof.Test262.AsyncThenable.parameter
#print axioms JsProof.Test262.AsyncThenable.focus
#print axioms JsProof.Test262.AsyncThenable.endCheck
#print axioms JsProof.Test262.AsyncThenable.assertion
#print axioms JsProof.Test262.AsyncThenable.helperCheck
#print axioms JsProof.Test262.AsyncThenable.reportedError
#print axioms JsProof.Test262.AsyncThenable.guarded
#print axioms JsProof.Test262.AsyncThenable.checks
#print axioms JsProof.Test262.AsyncThenable.Handler
#print axioms JsProof.Test262.AsyncThenable.safeArgs
#print axioms JsProof.Test262.AsyncThenable.handler
#print axioms JsProof.Test262.AsyncThenable.select
#print axioms JsProof.Test262.AsyncThenable.client
#print axioms JsProof.Test262.AsyncThenable.parse
#print axioms JsProof.Test262.AsyncThenable.parsed
#print axioms JsProof.Test262.AsyncThenable.Pass
#print axioms JsProof.Test262.AsyncThenable.pass
#print axioms JsProof.Test262.AsyncThenable.Pass.checked
#print axioms JsProof.Test262.AsyncThenable.Pass.completed
#print axioms JsProof.Test262.AsyncThenable.Tests.settleThenReject
#print axioms JsProof.Test262.AsyncThenable.Tests.lateThrow
#print axioms JsProof.Test262.AsyncThenable.Tests.throwFirst
#print axioms JsProof.Test262.AsyncThenable.Tests.pendingResolution
#print axioms JsProof.Test262.AsyncThenable.Tests.pendingThrow
#print axioms JsProof.Test262.AsyncThenable.Tests.throwingLookup
#print axioms JsProof.Test262.AsyncThenable.Tests.throwingLookupWrong
#print axioms JsProof.Test262.AsyncThenable.Tests.retainedIncrement
#print axioms JsProof.Test262.AsyncThenable.Tests.laterPair
#print axioms JsProof.Test262.AsyncThenable.Tests.arrayPosition
#print axioms JsProof.Test262.AsyncThenable.Tests.completionPosition
#print axioms JsProof.Test262.AsyncThenable.Tests.earliestWins
#print axioms JsProof.Test262.AsyncThenable.Tests.firstPositionLoses
#print axioms JsProof.Test262.AsyncThenable.Tests.duplicate
#print axioms JsProof.Test262.AsyncThenable.Tests.siblingBeforeInspect
#print axioms JsProof.Test262.AsyncThenable.Tests.withoutProgress
#print axioms JsProof.Test262.AsyncThenable.Tests.winnerAndPending
#print axioms JsProof.Test262.AsyncThenable.Tests.unhandledChild
#print axioms JsProof.Test262.AsyncThenable.Tests.doubleDone
#print axioms JsProof.Test262.AsyncThenable.Tests.maskedRejection
#print axioms JsProof.Test262.AsyncThenable.Tests.wrongExpected
#print axioms JsProof.Test262.AsyncThenable.Tests.strictWrong
#print axioms JsProof.Test262.AsyncThenable.Tests.preservedPush
#print axioms JsProof.Test262.AsyncThenable.Tests.wrongOrder
#print axioms JsProof.Test262.AsyncThenable.Tests.absentHelper
#print axioms JsProof.Test262.AsyncThenable.Tests.helperOnly
#print axioms JsProof.Test262.AsyncThenable.Tests.presentUndefined
#print axioms JsProof.Test262.AsyncThenable.Tests.absentUndefined
#print axioms JsProof.Test262.AsyncThenable.Tests.unboundResolve
#print axioms JsProof.Test262.AsyncThenable.Tests.unboundReject
#print axioms JsProof.Test262.AsyncThenable.Tests.emptyArrowShadow
#print axioms JsProof.Test262.AsyncThenable.Tests.executorShadow
#print axioms JsProof.Test262.AsyncThenable.Tests.wrongArrow
#print axioms JsProof.Test262.AsyncThenable.Tests.returnBreak
#print axioms JsProof.Test262.AsyncThenable.Tests.throwBreak
#print axioms JsProof.Test262.AsyncThenable.Tests.postfixBreak
#print axioms JsProof.Test262.AsyncThenable.Tests.coalescedOp
#print axioms JsProof.Test262.AsyncThenable.Tests.redeclare
#print axioms JsProof.Test262.AsyncThenable.Tests.innerGlobal
#print axioms JsProof.Test262.AsyncThenable.Tests.referSelf
#print axioms JsProof.Test262.AsyncThenable.Tests.earlyReference
#print axioms JsProof.Test262.AsyncThenable.Tests.unsupportedScript
#print axioms JsProof.Test262.AsyncThenable.Tests.fakeFailure
#print axioms JsProof.Test262.AsyncThenable.Tests.missingCounter
#print axioms JsProof.Test262.AsyncThenable.Tests.wrongScope
#print axioms JsProof.Test262.AsyncThenable.Tests.arrayHole
#print axioms JsProof.Test262.AsyncThenable.Tests.lateCount
#print axioms JsProof.Test262.AsyncThenable.Tests.lateCountWrong
#print axioms JsProof.Test262.AsyncThenable.Tests.sampleBeforeFinal
