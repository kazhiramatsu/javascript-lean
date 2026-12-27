import Test262Reflexivity
import Test262AsyncPromiseResolve
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPromiseResolve.Tests

private def verdict (helpers : Bool) (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse helpers input | return "unsupported"
  let some ready := f.launch | return "blocked"
  if let .assertion _ _ := ready then return "abrupt"
  let some s := f.run | return "blocked"
  if s.complete then return "passed"
  if !s.world.tasks.queue.isEmpty then return "unfinished"
  let notices := s.world.host.reports
  if notices.isEmpty then
    if !s.world.tasks.unhandled.isEmpty then return "unhandled"
    if let some (.pending _) := s.world.tasks.lookup s.info.cap.dest then return "pending"
    return "missing"
  if notices.length == 1 && notices != [Async.undef] then return "failed"
  if notices == [Async.undef] then
    if s.observation.isSome then return "unrelated"
    return "masked"
  return "inconclusive"

private def src_assignment := "var returnValue=null;var p=new Promise(function(a,b){returnValue=a(7);});assert.sameValue(returnValue,undefined);p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});"
theorem assignment : verdict false src_assignment = "passed" := by kernel_rfl

private def src_wrongObservation := "var returnValue=null;var p=new Promise(function(a,b){returnValue=a(8);});assert.sameValue(returnValue,undefined);p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});"
theorem wrongObservation : verdict false src_wrongObservation = "failed" := by kernel_rfl

private def src_wrongReturn := "var returnValue=null;var p=new Promise(function(a,b){returnValue=a(7);});assert.sameValue(returnValue,7);p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});"
theorem wrongReturn : verdict false src_wrongReturn = "abrupt" := by kernel_rfl

private def src_wrongDeferredReturn := "var returnValue=null;var resolve,reject;var p=new Promise(function(a,b){resolve=a;reject=b;});p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});returnValue=resolve(7);assert.sameValue(returnValue,7);"
theorem wrongDeferredReturn : verdict false src_wrongDeferredReturn = "abrupt" := by kernel_rfl

private def src_oldClaim := "var returnValue=null;var resolve,reject;var p=new Promise(function(a,b){resolve=a;reject=b;});p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});resolve(7);returnValue=reject(8);assert.sameValue(returnValue,undefined);"
theorem oldClaim : verdict false src_oldClaim = "passed" := by kernel_rfl

private def src_oldRejection := "var returnValue=null;var resolve,reject;var p=new Promise(function(a,b){resolve=a;reject=b;});p.then(function(){$DONE(\"unexpected\");},function(x){if(x!==8){$DONE(\"wrong\");return;}$DONE();});reject(8);returnValue=resolve(7);assert.sameValue(returnValue,undefined);"
theorem oldRejection : verdict false src_oldRejection = "passed" := by kernel_rfl

private def src_priorUnsettled := "var returnValue=null;var thenable={then:function(a){a(7);}};var resolve,reject;var p=new Promise(function(a,b){resolve=a;reject=b;});p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});resolve(thenable);returnValue=reject(8);assert.sameValue(returnValue,undefined);"
theorem priorUnsettled : verdict false src_priorUnsettled = "passed" := by kernel_rfl

private def src_wrongOldClaim := "var returnValue=null;var resolve,reject;var p=new Promise(function(a,b){resolve=a;reject=b;});p.then(function(){$DONE(\"unexpected\");},function(x){if(x!==8){$DONE(\"wrong\");return;}$DONE();});resolve(7);returnValue=reject(8);assert.sameValue(returnValue,undefined);"
theorem wrongOldClaim : verdict false src_wrongOldClaim = "failed" := by kernel_rfl

private def src_unsettled := "var returnValue=null;var thenable=new Promise(function(){});var p=new Promise(function(a,b){returnValue=a(thenable);});assert.sameValue(returnValue,undefined);p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});"
theorem unsettled : verdict false src_unsettled = "pending" := by kernel_rfl

private def src_unsettledReason := "var returnValue=null;var thenable=new Promise(function(){});var p=new Promise(function(a,b){returnValue=b(thenable);});assert.sameValue(returnValue,undefined);p.then(function(){$DONE(\"unexpected\");},function(x){if(x!==thenable){$DONE(\"wrong\");return;}$DONE();});"
theorem unsettledReason : verdict false src_unsettledReason = "passed" := by kernel_rfl

private def src_rejectionSkipsGetter := "var returnValue=null;var value={};var poisonedThen=Object.defineProperty({},\"then\",{get:function(){throw value;}});var p=new Promise(function(a,b){returnValue=b(poisonedThen);});assert.sameValue(returnValue,undefined);p.then(function(){$DONE(\"unexpected\");},function(x){if(x!==poisonedThen){$DONE(\"wrong\");return;}$DONE();});"
theorem rejectionSkipsGetter : verdict false src_rejectionSkipsGetter = "passed" := by kernel_rfl

private def src_accessThrows := "var returnValue=null;var value={};var poisonedThen=Object.defineProperty({},\"then\",{get:function(){throw value;}});var p=new Promise(function(a,b){returnValue=a(poisonedThen);});assert.sameValue(returnValue,undefined);p.then(function(){$DONE(\"unexpected\");},function(x){if(x!==value){$DONE(\"wrong\");return;}$DONE();});"
theorem accessThrows : verdict false src_accessThrows = "passed" := by kernel_rfl

private def src_getterIdentity := "var returnValue=null;var value={};var poisonedThen=Object.defineProperty({},\"then\",{get:function(){throw value;}});var p=new Promise(function(a,b){returnValue=a(poisonedThen);});assert.sameValue(returnValue,undefined);p.then(function(){$DONE(\"unexpected\");},function(x){if(x!==poisonedThen){$DONE(\"wrong\");return;}$DONE();});"
theorem getterIdentity : verdict false src_getterIdentity = "failed" := by kernel_rfl

private def src_speciesThrows := "var returnValue=null;var value={};var thenable=Promise.resolve();thenable.constructor={};Object.defineProperty(thenable.constructor,Symbol.species,{get:function(){throw value;}});var p=new Promise(function(a,b){returnValue=a(thenable);});assert.sameValue(returnValue,undefined);asyncTest(function(){return p.then(function(){throw new Test262Error(\"unexpected\");},function(v){assert.sameValue(v,value);});});"
theorem speciesThrows : verdict true src_speciesThrows = "passed" := by kernel_rfl

private def src_speciesMismatch := "var returnValue=null;var value={};var thenable=Promise.resolve();thenable.constructor={};Object.defineProperty(thenable.constructor,Symbol.species,{get:function(){throw value;}});var p=new Promise(function(a,b){returnValue=a(thenable);});assert.sameValue(returnValue,undefined);asyncTest(function(){return p.then(function(){throw new Test262Error(\"unexpected\");},function(v){assert.sameValue(v,thenable);});});"
theorem speciesMismatch : verdict true src_speciesMismatch = "failed" := by kernel_rfl

private def src_speciesAbsent := "var returnValue=null;var value={};var thenable=Promise.resolve();var p=new Promise(function(a,b){returnValue=a(thenable);});assert.sameValue(returnValue,undefined);asyncTest(function(){return p.then(function(){throw new Test262Error(\"unexpected\");},function(v){assert.sameValue(v,value);});});"
theorem speciesAbsent : verdict true src_speciesAbsent = "failed" := by kernel_rfl

private def src_poisonWithoutHelper := "var returnValue=null;var value={};var thenable=Promise.resolve();thenable.constructor={};Object.defineProperty(thenable.constructor,Symbol.species,{get:function(){throw value;}});var p=new Promise(function(a,b){returnValue=a(thenable);});assert.sameValue(returnValue,undefined);asyncTest(function(){return p.then(function(){throw new Test262Error(\"unexpected\");},function(v){assert.sameValue(v,value);});});"
theorem poisonWithoutHelper : verdict false src_poisonWithoutHelper = "unsupported" := by kernel_rfl

private def src_directWrongProfile := "var returnValue=null;var p=new Promise(function(a,b){returnValue=a(7);});assert.sameValue(returnValue,undefined);p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});"
theorem directWrongProfile : verdict true src_directWrongProfile = "unsupported" := by kernel_rfl

private def src_retainedCall := "var returnValue=null;var lateCallCount=0;var thenable=Promise.resolve();thenable.then=function(a){a(7);};var p=new Promise(function(a,b){returnValue=a(thenable);});assert.sameValue(returnValue,undefined);thenable.then=function(){lateCallCount+=1;};p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}if(lateCallCount>0){$DONE(\"late\");}$DONE();},function(){$DONE(\"unexpected\");});"
theorem retainedCall : verdict false src_retainedCall = "passed" := by kernel_rfl

private def src_throwAfterClaim := "var thenable={then:function(a){a();throw 42;}};function executor(a,b){a(thenable);throw 13;}new Promise(executor).then($DONE,$DONE);"
theorem throwAfterClaim : verdict false src_throwAfterClaim = "passed" := by kernel_rfl

private def src_throwBeforeClaim := "var thenable={then:function(a){a();}};function executor(a,b){throw 13;a(thenable);}new Promise(executor).then($DONE,$DONE);"
theorem throwBeforeClaim : verdict false src_throwBeforeClaim = "failed" := by kernel_rfl

private def src_maskedByDone := "function executor(a,b){b();}new Promise(executor).then($DONE,$DONE);"
theorem maskedByDone : verdict false src_maskedByDone = "masked" := by kernel_rfl

private def src_self := "var returnValue=null;var resolve,reject;var p=new Promise(function(a,b){resolve=a;reject=b;});p.then(function(){$DONE(\"unexpected\");},function(r){if(!r){$DONE(\"missing\");return;}if(r.constructor!==TypeError){$DONE(\"kind\");return;}$DONE();});returnValue=resolve(p);assert.sameValue(returnValue,undefined);"
theorem self : verdict false src_self = "passed" := by kernel_rfl

private def src_wrongSelf := "var returnValue=null;var resolve,reject;var p=new Promise(function(a,b){resolve=a;reject=b;});p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});returnValue=resolve(p);assert.sameValue(returnValue,undefined);"
theorem wrongSelf : verdict false src_wrongSelf = "failed" := by kernel_rfl

private def src_forwardRejection := "var returnValue=null;var p=new Promise(function(a,b){returnValue=b(8);});assert.sameValue(returnValue,undefined);p.then(function(){$DONE(\"unexpected\");}).then(function(){$DONE(\"unexpected\");},function(x){if(x!==8){$DONE(\"wrong\");return;}$DONE();});"
theorem forwardRejection : verdict false src_forwardRejection = "passed" := by kernel_rfl

private def src_reserved := "var returnValue=null;var p=new Promise(function(Promise,b){returnValue=a(7);});assert.sameValue(returnValue,undefined);p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});"
theorem reserved : verdict false src_reserved = "unsupported" := by kernel_rfl

private def src_hiddenReturn := "var returnValue=null;var p=new Promise(function(a,returnValue){returnValue=a(7);});assert.sameValue(returnValue,undefined);p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});"
theorem hiddenReturn : verdict false src_hiddenReturn = "unsupported" := by kernel_rfl

private def src_hiddenArgument := "var returnValue=null;var value={};var thenable=Promise.resolve();var p=new Promise(function(a,thenable){returnValue=a(thenable);});assert.sameValue(returnValue,undefined);p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});"
theorem hiddenArgument : verdict false src_hiddenArgument = "unsupported" := by kernel_rfl

private def src_badCall := "var returnValue=null;var p=new Promise(function(a,b){returnValue=return a(7);});assert.sameValue(returnValue,undefined);p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});"
theorem badCall : verdict false src_badCall = "unsupported" := by kernel_rfl

private def src_missingDeclaration := "var p=new Promise(function(a,b){returnValue=a(7);});assert.sameValue(returnValue,undefined);p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});"
theorem missingDeclaration : verdict false src_missingDeclaration = "unsupported" := by kernel_rfl

private def src_duplicate := "var returnValue=null;var returnValue=null;var p=new Promise(function(a,b){returnValue=a(7);});assert.sameValue(returnValue,undefined);p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});"
theorem duplicate : verdict false src_duplicate = "unsupported" := by kernel_rfl

private def src_dynamicReturn := "var returnValue=null;var p=new Promise(function(a,b){globalThis.returnValue=a(7);});assert.sameValue(returnValue,undefined);p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});"
theorem dynamicReturn : verdict false src_dynamicReturn = "unsupported" := by kernel_rfl

private def src_strictLine := "var returnValue=null;var value={};var thenable=Promise.resolve();thenable.constructor={};Object.defineProperty(thenable.constructor,Symbol.species,{get:function(){throw\nvalue;}});var p=new Promise(function(a,b){returnValue=a(thenable);});assert.sameValue(returnValue,undefined);p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});"
theorem strictLine : verdict false src_strictLine = "unsupported" := by kernel_rfl

private def src_splitNot := "var returnValue=null;var p=new Promise(function(a,b){returnValue=a(7);});assert.sameValue(returnValue,undefined);p.then(function(x){if(x! ==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});"
theorem splitNot : verdict false src_splitNot = "unsupported" := by kernel_rfl

private def src_tail := "var returnValue=null;var p=new Promise(function(a,b){returnValue=a(7);});assert.sameValue(returnValue,undefined);p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});$DONE();"
theorem tail : verdict false src_tail = "unsupported" := by kernel_rfl

private def src_badEscape := "var returnValue=null;var resolve,reject;var p=new Promise(function(resolve,b){resolve=resolve;reject=b;});p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});returnValue=resolve(7);assert.sameValue(returnValue,undefined);"
theorem badEscape : verdict false src_badEscape = "unsupported" := by kernel_rfl

private def src_unbound := "var returnValue=null;var resolve,reject;var p=new Promise(function(a,b){resolve=a;});p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});returnValue=reject(7);assert.sameValue(returnValue,undefined);"
theorem unbound : verdict false src_unbound = "unsupported" := by kernel_rfl

private def src_unrelated := "var returnValue=null;var p=new Promise(function(a,b){returnValue=init(7);});assert.sameValue(returnValue,undefined);p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});"
theorem unrelated : verdict false src_unrelated = "unsupported" := by kernel_rfl

private def src_lateShadow := "var returnValue=null;var lateCallCount=0;var thenable=Promise.resolve();thenable.then=function(a){a(7);};var p=new Promise(function(a,b){returnValue=a(thenable);});assert.sameValue(returnValue,undefined);thenable.then=function(){lateCallCount+=1;};p.then(function(lateCallCount){if(lateCallCount!==7){$DONE(\"wrong\");return;}if(lateCallCount>0){$DONE(\"late\");}$DONE();},function(){$DONE(\"unexpected\");});"
theorem lateShadow : verdict false src_lateShadow = "unsupported" := by kernel_rfl

private def src_justSetter := "var returnValue=null;var p=new Promise(function(a,b){a(7);});assert.sameValue(returnValue,undefined);p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});"
theorem justSetter : verdict false src_justSetter = "unsupported" := by kernel_rfl

private def src_wrongInitializer := "var returnValue=undefined;var p=new Promise(function(a,b){returnValue=a(7);});assert.sameValue(returnValue,undefined);p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});"
theorem wrongInitializer : verdict false src_wrongInitializer = "unsupported" := by kernel_rfl

private def src_keyCollision := "var returnValue=null;var value={};var thenable=Promise.resolve();thenable.constructor={};Object.defineProperty(thenable.constructor,Symbol.iterator,{get:function(){throw value;}});var p=new Promise(function(a,b){returnValue=a(thenable);});assert.sameValue(returnValue,undefined);p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});"
theorem keyCollision : verdict false src_keyCollision = "unsupported" := by kernel_rfl

private def src_unrelatedPending := "var thenable=new Promise(function(){});var returnValue=null;var p=new Promise(function(a,b){returnValue=a(7);});assert.sameValue(returnValue,undefined);p.then(function(x){if(x!==7){$DONE(\"wrong\");return;}$DONE();},function(){$DONE(\"unexpected\");});"
theorem unrelatedPending : verdict false src_unrelatedPending = "unrelated" := by kernel_rfl

private def snapshot (src : String) : Option Snapshot := do
  let .ok ts := lexAll src | none
  let f ← parse false ts
  f.run

private def captured (src : String) : Option Receipt := do
  let final ← snapshot src
  final.info.receipt

private def stillPending (src : String) : Option Bool := do
  let receipt ← captured src
  let some (.pending _) := receipt.exited.tasks.lookup receipt.cap.dest | return false
  return receipt.exited.claimed.contains receipt.cap.token

theorem unresolvedButTaken : stillPending src_priorUnsettled = some true := by kernel_rfl

theorem immediateSelf : (captured src_self).map (fun r => r.exited.typeErrors) =
    some [0] := by kernel_rfl

theorem getterBypass : (captured src_rejectionSkipsGetter).map
    (fun r => r.exited.trace.any fun e =>
      match e with | .get _ => true | _ => false) = some false := by kernel_rfl

theorem originalMethod : (snapshot src_retainedCall).bind (fun s => s.world.read "lateCallCount") =
    some (PromiseMethod.number 0) := by kernel_rfl

end JsProof.Test262.AsyncPromiseResolve.Tests

#print axioms JsProof.Test262.AsyncPromiseResolve.Watch
#print axioms JsProof.Test262.AsyncPromiseResolve.Request
#print axioms JsProof.Test262.AsyncPromiseResolve.Timing
#print axioms JsProof.Test262.AsyncPromiseResolve.Entry
#print axioms JsProof.Test262.AsyncPromiseResolve.File
#print axioms JsProof.Test262.AsyncPromiseResolve.File.helper
#print axioms JsProof.Test262.AsyncPromiseResolve.Receipt
#print axioms JsProof.Test262.AsyncPromiseResolve.Receipt.written
#print axioms JsProof.Test262.AsyncPromiseResolve.Inspection
#print axioms JsProof.Test262.AsyncPromiseResolve.Hooks
#print axioms JsProof.Test262.AsyncPromiseResolve.Context
#print axioms JsProof.Test262.AsyncPromiseResolve.Snapshot
#print axioms JsProof.Test262.AsyncPromiseResolve.Launch
#print axioms JsProof.Test262.AsyncPromiseResolve.resolver
#print axioms JsProof.Test262.AsyncPromiseResolve.assign
#print axioms JsProof.Test262.AsyncPromiseResolve.Assigned
#print axioms JsProof.Test262.AsyncPromiseResolve.resolver_iff
#print axioms JsProof.Test262.AsyncPromiseResolve.assign_iff
#print axioms JsProof.Test262.AsyncPromiseResolve.Assigned.effects
#print axioms JsProof.Test262.AsyncPromiseResolve.Assigned.readback
#print axioms JsProof.Test262.AsyncPromiseResolve.Assigned.ignored
#print axioms JsProof.Test262.AsyncPromiseResolve.Assigned.retained
#print axioms JsProof.Test262.AsyncPromiseResolve.throw_after_call
#print axioms JsProof.Test262.AsyncPromiseResolve.lateReport
#print axioms JsProof.Test262.AsyncPromiseResolve.watchLink
#print axioms JsProof.Test262.AsyncPromiseResolve.lateBody
#print axioms JsProof.Test262.AsyncPromiseResolve.speciesBody
#print axioms JsProof.Test262.AsyncPromiseResolve.Action
#print axioms JsProof.Test262.AsyncPromiseResolve.select
#print axioms JsProof.Test262.AsyncPromiseResolve.applyAction
#print axioms JsProof.Test262.AsyncPromiseResolve.dispatch
#print axioms JsProof.Test262.AsyncPromiseResolve.machine
#print axioms JsProof.Test262.AsyncPromiseResolve.step_effects
#print axioms JsProof.Test262.AsyncPromiseResolve.job_effects
#print axioms JsProof.Test262.AsyncPromiseResolve.species_throws
#print axioms JsProof.Test262.AsyncPromiseResolve.retained_method
#print axioms JsProof.Test262.AsyncPromiseResolve.doneWatch
#print axioms JsProof.Test262.AsyncPromiseResolve.helperLink
#print axioms JsProof.Test262.AsyncPromiseResolve.register
#print axioms JsProof.Test262.AsyncPromiseResolve.prepare
#print axioms JsProof.Test262.AsyncPromiseResolve.replace
#print axioms JsProof.Test262.AsyncPromiseResolve.override
#print axioms JsProof.Test262.AsyncPromiseResolve.priorCall
#print axioms JsProof.Test262.AsyncPromiseResolve.external
#print axioms JsProof.Test262.AsyncPromiseResolve.assertion
#print axioms JsProof.Test262.AsyncPromiseResolve.immediateEntry
#print axioms JsProof.Test262.AsyncPromiseResolve.deferredEntry
#print axioms JsProof.Test262.AsyncPromiseResolve.enter
#print axioms JsProof.Test262.AsyncPromiseResolve.File.launch
#print axioms JsProof.Test262.AsyncPromiseResolve.registration
#print axioms JsProof.Test262.AsyncPromiseResolve.prepared
#print axioms JsProof.Test262.AsyncPromiseResolve.replaced
#print axioms JsProof.Test262.AsyncPromiseResolve.checked
#print axioms JsProof.Test262.AsyncPromiseResolve.overridden
#print axioms JsProof.Test262.AsyncPromiseResolve.previous
#print axioms JsProof.Test262.AsyncPromiseResolve.Cut
#print axioms JsProof.Test262.AsyncPromiseResolve.Cut.segment
#print axioms JsProof.Test262.AsyncPromiseResolve.Cut.prepend
#print axioms JsProof.Test262.AsyncPromiseResolve.immediate_cut
#print axioms JsProof.Test262.AsyncPromiseResolve.deferred_cut
#print axioms JsProof.Test262.AsyncPromiseResolve.Setup
#print axioms JsProof.Test262.AsyncPromiseResolve.Setup.segment
#print axioms JsProof.Test262.AsyncPromiseResolve.launched
#print axioms JsProof.Test262.AsyncPromiseResolve.File.runWith
#print axioms JsProof.Test262.AsyncPromiseResolve.File.run
#print axioms JsProof.Test262.AsyncPromiseResolve.Execution
#print axioms JsProof.Test262.AsyncPromiseResolve.runWith_iff
#print axioms JsProof.Test262.AsyncPromiseResolve.assertion_stops
#print axioms JsProof.Test262.AsyncPromiseResolve.Execution.unique
#print axioms JsProof.Test262.AsyncPromiseResolve.Execution.replay
#print axioms JsProof.Test262.AsyncPromiseResolve.Execution.effects
#print axioms JsProof.Test262.AsyncPromiseResolve.Execution.changes
#print axioms JsProof.Test262.AsyncPromiseResolve.Execution.from_empty
#print axioms JsProof.Test262.AsyncPromiseResolve.Execution.measured
#print axioms JsProof.Test262.AsyncPromiseResolve.Execution.fifo
#print axioms JsProof.Test262.AsyncPromiseResolve.Execution.settled
#print axioms JsProof.Test262.AsyncPromiseResolve.finished
#print axioms JsProof.Test262.AsyncPromiseResolve.permits
#print axioms JsProof.Test262.AsyncPromiseResolve.Snapshot.observation
#print axioms JsProof.Test262.AsyncPromiseResolve.Snapshot.complete
#print axioms JsProof.Test262.AsyncPromiseResolve.File.check
#print axioms JsProof.Test262.AsyncPromiseResolve.File.Success
#print axioms JsProof.Test262.AsyncPromiseResolve.File.check_iff
#print axioms JsProof.Test262.AsyncPromiseResolve.Observation
#print axioms JsProof.Test262.AsyncPromiseResolve.finished_iff
#print axioms JsProof.Test262.AsyncPromiseResolve.observed
#print axioms JsProof.Test262.AsyncPromiseResolve.allowed_slots
#print axioms JsProof.Test262.AsyncPromiseResolve.Written
#print axioms JsProof.Test262.AsyncPromiseResolve.Execution.assignment
#print axioms JsProof.Test262.AsyncPromiseResolve.File.Post
#print axioms JsProof.Test262.AsyncPromiseResolve.File.Success.post
#print axioms JsProof.Test262.AsyncPromiseResolve.Tokens
#print axioms JsProof.Test262.AsyncPromiseResolve.Reader
#print axioms JsProof.Test262.AsyncPromiseResolve.extra
#print axioms JsProof.Test262.AsyncPromiseResolve.scan
#print axioms JsProof.Test262.AsyncPromiseResolve.lexAll
#print axioms JsProof.Test262.AsyncPromiseResolve.Scanned
#print axioms JsProof.Test262.AsyncPromiseResolve.scan_sound
#print axioms JsProof.Test262.AsyncPromiseResolve.argumentExpr
#print axioms JsProof.Test262.AsyncPromiseResolve.plainCall
#print axioms JsProof.Test262.AsyncPromiseResolve.allowedInit
#print axioms JsProof.Test262.AsyncPromiseResolve.declaration
#print axioms JsProof.Test262.AsyncPromiseResolve.declarations
#print axioms JsProof.Test262.AsyncPromiseResolve.readSpecies
#print axioms JsProof.Test262.AsyncPromiseResolve.custom
#print axioms JsProof.Test262.AsyncPromiseResolve.late
#print axioms JsProof.Test262.AsyncPromiseResolve.named
#print axioms JsProof.Test262.AsyncPromiseResolve.Arm
#print axioms JsProof.Test262.AsyncPromiseResolve.guardTest
#print axioms JsProof.Test262.AsyncPromiseResolve.complaint
#print axioms JsProof.Test262.AsyncPromiseResolve.lateGuard
#print axioms JsProof.Test262.AsyncPromiseResolve.direct
#print axioms JsProof.Test262.AsyncPromiseResolve.readArm
#print axioms JsProof.Test262.AsyncPromiseResolve.reader
#print axioms JsProof.Test262.AsyncPromiseResolve.readAssertion
#print axioms JsProof.Test262.AsyncPromiseResolve.readInvoke
#print axioms JsProof.Test262.AsyncPromiseResolve.readSaved
#print axioms JsProof.Test262.AsyncPromiseResolve.escapes
#print axioms JsProof.Test262.AsyncPromiseResolve.deferred
#print axioms JsProof.Test262.AsyncPromiseResolve.readTarget
#print axioms JsProof.Test262.AsyncPromiseResolve.readFile
#print axioms JsProof.Test262.AsyncPromiseResolve.parse
#print axioms JsProof.Test262.AsyncPromiseResolve.parse_iff
#print axioms JsProof.Test262.AsyncPromiseResolve.Pass
#print axioms JsProof.Test262.AsyncPromiseResolve.pass
#print axioms JsProof.Test262.AsyncPromiseResolve.Pass.checked
#print axioms JsProof.Test262.AsyncPromiseResolve.Pass.completed
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.assignment
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.wrongObservation
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.wrongReturn
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.wrongDeferredReturn
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.oldClaim
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.oldRejection
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.priorUnsettled
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.wrongOldClaim
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.unsettled
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.unsettledReason
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.rejectionSkipsGetter
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.accessThrows
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.getterIdentity
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.speciesThrows
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.speciesMismatch
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.speciesAbsent
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.poisonWithoutHelper
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.directWrongProfile
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.retainedCall
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.throwAfterClaim
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.throwBeforeClaim
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.maskedByDone
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.self
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.wrongSelf
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.forwardRejection
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.reserved
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.hiddenReturn
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.hiddenArgument
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.badCall
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.missingDeclaration
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.duplicate
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.dynamicReturn
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.strictLine
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.splitNot
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.tail
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.badEscape
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.unbound
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.unrelated
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.lateShadow
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.justSetter
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.wrongInitializer
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.keyCollision
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.unrelatedPending
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.unresolvedButTaken
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.immediateSelf
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.getterBypass
#print axioms JsProof.Test262.AsyncPromiseResolve.Tests.originalMethod
