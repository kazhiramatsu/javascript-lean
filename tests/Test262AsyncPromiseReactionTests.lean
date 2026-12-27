import Test262Reflexivity
import Test262AsyncPromiseReaction
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPromiseReaction.Tests

private def verdict (helpers : Bool) (src : String) : String := Id.run do
  let .ok input := lexAll src | return "unsupported"
  let some f := parse helpers input | return "unsupported"
  let some s := f.run false | return "blocked"
  let some t := f.run true | return "blocked"
  if check .both f then return "passed"
  if check .sloppy f then return "sloppy"
  if check .strict f then return "strict"
  if !s.core.tasks.unhandled.isEmpty && !t.core.tasks.unhandled.isEmpty then return "unhandled"
  let notices := (view s.core.trace).reports
  if notices.isEmpty then return "pending"
  if notices.length == 2 then return "duplicate"
  if notices.length == 1 && notices != [Async.undef] then return "failed"
  return "inconclusive"

private def src_sloppyOnly := "var expectedThis=this,obj={};var p=Promise.resolve(obj).then(function(arg){if(this!==expectedThis){$DONE(\"unexpected\");return;}$DONE();},function(){$DONE(\"bad\");});"
theorem sloppyOnly : verdict false src_sloppyOnly = "sloppy" := by kernel_rfl

private def src_strictOnly := "var expectedThis=undefined,obj={};var p=Promise.reject(obj).then(function(){$DONE(\"bad\");},function(arg){if(this!==expectedThis){$DONE(\"unexpected\");return;}$DONE();});"
theorem strictOnly : verdict false src_strictOnly = "strict" := by kernel_rfl

private def src_arityZeroParameters := "var obj={};var p=Promise.resolve(obj).then(function(){if(arguments.length!==1){$DONE(\"unexpected\");return;}$DONE();},function(){$DONE(\"bad\");});"
theorem arityZeroParameters : verdict false src_arityZeroParameters = "passed" := by kernel_rfl

private def src_wrongArity := "var obj={};var p=Promise.resolve(obj).then(function(arg){if(arguments.length!==0){$DONE(\"unexpected\");return;}$DONE();},function(){$DONE(\"bad\");});"
theorem wrongArity : verdict false src_wrongArity = "failed" := by kernel_rfl

private def src_identityCase := "var obj={};var p=Promise.resolve(obj).then().then().then(function(arg){if(arg!==obj){$DONE(\"unexpected\");return;}$DONE();},function(){$DONE(\"bad\");});"
theorem identityCase : verdict false src_identityCase = "passed" := by kernel_rfl

private def src_throwerCase := "var obj={};var p=Promise.reject(obj).then().then().then(function(){$DONE(\"bad\");},function(arg){if(arg!==obj){$DONE(\"unexpected\");return;}$DONE();});"
theorem throwerCase : verdict false src_throwerCase = "passed" := by kernel_rfl

private def src_wrongPolarity := "var obj={};var p=Promise.reject(obj).then().then(function(arg){if(arg!==obj){$DONE(\"unexpected\");return;}$DONE();},function(){$DONE(\"bad\");});"
theorem wrongPolarity : verdict false src_wrongPolarity = "failed" := by kernel_rfl

private def src_twice := "var obj={};var p=Promise.resolve(obj).then(function(){$DONE();$DONE();},function(){$DONE(\"bad\");});"
theorem twice : verdict false src_twice = "duplicate" := by kernel_rfl

private def src_ordered := "var promise=new Promise(function(a){a();});var log=\"\";promise.then(function(){log+=\"x\";});promise.then(function(){log+=\"y\";});promise.then(function(arg){if(log!==\"xy\"){$DONE(\"unexpected\");return;}$DONE();});"
theorem ordered : verdict false src_ordered = "passed" := by kernel_rfl

private def src_outOfOrder := "var promise=new Promise(function(a){a();});var log=\"\";promise.then(function(){log+=\"x\";});promise.then(function(){log+=\"y\";});promise.then(function(arg){if(log!==\"yx\"){$DONE(\"unexpected\");return;}$DONE();});"
theorem outOfOrder : verdict false src_outOfOrder = "failed" := by kernel_rfl

private def src_twoByteLog := "var promise=new Promise(function(a){a();});var log=\"\";promise.then(function(){log+=\"π\";});promise.then(function(){log+=\"🌙\";});promise.then(function(arg){if(log!==\"π🌙\"){$DONE(\"unexpected\");return;}$DONE();});"
theorem twoByteLog : verdict false src_twoByteLog = "passed" := by kernel_rfl

private def src_lookupBeforeRun := "var callCount=0;var prms=new Promise(function(a){a();});Object.defineProperty(prms,\"constructor\",{get:function(){callCount+=1;return Promise;}});prms.then();prms.then(function(arg){if(callCount!==2){$DONE(\"unexpected\");return;}$DONE();});"
theorem lookupBeforeRun : verdict false src_lookupBeforeRun = "passed" := by kernel_rfl

private def src_wrongLookup := "var callCount=0;var prms=new Promise(function(a){a();});Object.defineProperty(prms,\"constructor\",{get:function(){callCount+=1;return Promise;}});prms.then();prms.then(function(arg){if(callCount!==1){$DONE(\"unexpected\");return;}$DONE();});"
theorem wrongLookup : verdict false src_wrongLookup = "failed" := by kernel_rfl

private def src_caught := "var promise=new Promise(function(a){a();});var log=\"\";promise.then(function(){log+=\"x\";throw new Error();log+=\"z\";}).catch(function(arg){if(log!==\"x\"){$DONE(\"unexpected\");return;}$DONE();});"
theorem caught : verdict false src_caught = "passed" := by kernel_rfl

private def src_unhandledSibling := "var promise=new Promise(function(a){a();});var log=\"\";promise.then(function(){log+=\"x\";throw new Error();});promise.then(function(arg){if(log!==\"x\"){$DONE(\"unexpected\");return;}$DONE();});"
theorem unhandledSibling : verdict false src_unhandledSibling = "unhandled" := by kernel_rfl

private def src_afterNotification := "var promise=new Promise(function(a){a();});var log=\"\";promise.then(function(){$DONE();});promise.then(function(){throw new Error();});"
theorem afterNotification : verdict false src_afterNotification = "unhandled" := by kernel_rfl

private def src_deferredSlot := "var sequence=[],pResolve,p=new Promise(function(a,b){pResolve=a;});sequence.push(1);p.then(function(){sequence.push(3);assert.sameValue(sequence.length,3);checkSequence(sequence);}).then($DONE,$DONE);Promise.resolve().then(function(){sequence.push(2);pResolve();});"
theorem deferredSlot : verdict true src_deferredSlot = "passed" := by kernel_rfl

private def src_wrongSequence := "var sequence=[],pResolve,p=new Promise(function(a,b){pResolve=a;});sequence.push(1);p.then(function(){sequence.push(3);assert.sameValue(sequence.length,3);checkSequence(sequence);}).then($DONE,$DONE);Promise.resolve().then(function(){sequence.push(4);pResolve();});"
theorem wrongSequence : verdict true src_wrongSequence = "failed" := by kernel_rfl

private def src_wrongLength := "var sequence=[],pResolve,p=new Promise(function(a,b){pResolve=a;});sequence.push(1);p.then(function(){sequence.push(3);assert.sameValue(sequence.length,2);checkSequence(sequence);}).then($DONE,$DONE);Promise.resolve().then(function(){sequence.push(2);pResolve();});"
theorem wrongLength : verdict true src_wrongLength = "failed" := by kernel_rfl

private def src_neverResolved := "var sequence=[],pResolve,p=new Promise(function(a,b){pResolve=a;});sequence.push(1);p.then(function(){sequence.push(3);assert.sameValue(sequence.length,3);checkSequence(sequence);}).then($DONE,$DONE);"
theorem neverResolved : verdict true src_neverResolved = "pending" := by kernel_rfl

private def src_reentrantSubscription := "var sequence=[],pResolve,p=new Promise(function(a,b){pResolve=a;});sequence.push(1);Promise.resolve().then(function(){sequence.push(2);p.then(function(){sequence.push(3);assert.sameValue(sequence.length,3);checkSequence(sequence);}).then($DONE,$DONE);pResolve();});"
theorem reentrantSubscription : verdict true src_reentrantSubscription = "passed" := by kernel_rfl

private def src_modeHelperDenied := "var sequence=[],pResolve,p=new Promise(function(a,b){pResolve=a;});sequence.push(1);p.then(function(){sequence.push(3);assert.sameValue(sequence.length,3);checkSequence(sequence);}).then($DONE,$DONE);Promise.resolve().then(function(){sequence.push(2);pResolve();});"
theorem modeHelperDenied : verdict false src_modeHelperDenied = "unsupported" := by kernel_rfl

private def src_unrequestedHelper := "var expectedThis=this,obj={};var p=Promise.resolve(obj).then(function(arg){if(this!==expectedThis){$DONE(\"unexpected\");return;}$DONE();},function(){$DONE(\"bad\");});"
theorem unrequestedHelper : verdict true src_unrequestedHelper = "unsupported" := by kernel_rfl

private def src_extra := "var promise=new Promise(function(a){a();});var log=\"\";promise.then(function(){log+=\"x\";});promise.then(function(){log+=\"y\";});promise.then(function(arg){if(log!==\"xy\"){$DONE(\"unexpected\");return;}$DONE();});$DONE();"
theorem extra : verdict false src_extra = "unsupported" := by kernel_rfl

private def src_badComparison := "var expectedThis=this,obj={};var p=Promise.resolve(obj).then(function(arg){if(this! ==expectedThis){$DONE(\"unexpected\");return;}$DONE();},function(){$DONE(\"bad\");});"
theorem badComparison : verdict false src_badComparison = "unsupported" := by kernel_rfl

private def src_localDirective := "var expectedThis=undefined,obj={};var p=Promise.reject(obj).then(function(){$DONE(\"bad\");},function(arg){\"use strict\";if(this!==expectedThis){$DONE(\"unexpected\");return;}$DONE();});"
theorem localDirective : verdict false src_localDirective = "unsupported" := by kernel_rfl

private def src_badKey := "var callCount=0;var prms=new Promise(function(a){a();});Object.defineProperty(prms,\"then\",{get:function(){callCount+=1;return Promise;}});prms.then();prms.then(function(arg){if(callCount!==2){$DONE(\"unexpected\");return;}$DONE();});"
theorem badKey : verdict false src_badKey = "unsupported" := by kernel_rfl

private def src_getterBreak := "var callCount=0;var prms=new Promise(function(a){a();});Object.defineProperty(prms,\"constructor\",{get:function(){callCount+=1;return/*\n*/Promise;}});prms.then();prms.then(function(arg){if(callCount!==2){$DONE(\"unexpected\");return;}$DONE();});"
theorem getterBreak : verdict false src_getterBreak = "unsupported" := by kernel_rfl

private def src_shadowPromise := "var promise=new Promise(function(Promise){a();});var log=\"\";promise.then(function(){log+=\"x\";});promise.then(function(){log+=\"y\";});promise.then(function(arg){if(log!==\"xy\"){$DONE(\"unexpected\");return;}$DONE();});"
theorem shadowPromise : verdict false src_shadowPromise = "unsupported" := by kernel_rfl

private def src_shadowObject := "var expectedThis=this,obj={};var p=Promise.resolve(obj).then(function(obj){if(this!==expectedThis){$DONE(\"unexpected\");return;}$DONE();},function(){$DONE(\"bad\");});"
theorem shadowObject : verdict false src_shadowObject = "unsupported" := by kernel_rfl

private def src_shadowArguments := "var expectedThis=this,obj={};var p=Promise.resolve(obj).then(function(arguments){if(this!==expectedThis){$DONE(\"unexpected\");return;}$DONE();},function(){$DONE(\"bad\");});"
theorem shadowArguments : verdict false src_shadowArguments = "unsupported" := by kernel_rfl

private def src_shadowExpectedThis := "var expectedThis=this,obj={};var p=Promise.resolve(obj).then(function(expectedThis){if(this!==expectedThis){$DONE(\"unexpected\");return;}$DONE();},function(){$DONE(\"bad\");});"
theorem shadowExpectedThis : verdict false src_shadowExpectedThis = "unsupported" := by kernel_rfl

private def src_globalMutation := "var promise=new Promise(function(a){a();});var log=\"\";promise.then(function(){this.log+=\"x\";});promise.then(function(){log+=\"y\";});promise.then(function(arg){if(log!==\"xy\"){$DONE(\"unexpected\");return;}$DONE();});"
theorem globalMutation : verdict false src_globalMutation = "unsupported" := by kernel_rfl

private def src_otherBinding := "var expectedThis=undefined,obj={};var obj=Promise.reject(obj).then(function(){$DONE(\"bad\");},function(arg){if(this!==expectedThis){$DONE(\"unexpected\");return;}$DONE();});"
theorem otherBinding : verdict false src_otherBinding = "unsupported" := by kernel_rfl

private def src_unknownParam := "var expectedThis=undefined,obj={};var p=Promise.reject(obj).then(function(){$DONE(\"bad\");},function(arg){if(other!==expectedThis){$DONE(\"unexpected\");return;}$DONE();});"
theorem unknownParam : verdict false src_unknownParam = "unsupported" := by kernel_rfl

private def src_omittedReturn := "var expectedThis=undefined,obj={};var p=Promise.reject(obj).then(function(){$DONE(\"bad\");},function(arg){if(this!==expectedThis){$DONE(\"unexpected\");}$DONE();});"
theorem omittedReturn : verdict false src_omittedReturn = "unsupported" := by kernel_rfl

private def src_callExpression := "var expectedThis=undefined,obj={};var p=Promise.reject(obj).then(function(){$DONE(\"bad\");},function(arg){if(arg()!==expectedThis){$DONE(\"unexpected\");return;}$DONE();});"
theorem callExpression : verdict false src_callExpression = "unsupported" := by kernel_rfl

private def src_throwLine := "var promise=new Promise(function(a){a();});var log=\"\";promise.then(function(){log+=\"x\";throw\nnew Error();log+=\"z\";}).catch(function(arg){if(log!==\"x\"){$DONE(\"unexpected\");return;}$DONE();});"
theorem throwLine : verdict false src_throwLine = "unsupported" := by kernel_rfl

private def src_sentinel := "var expectedThis=this,obj={};var p=Promise.resolve(obj).then(function(arg){if(this!==expectedThis){$DONE(\"\");return;}$DONE();},function(){$DONE(\"bad\");});"
theorem sentinel : verdict false src_sentinel = "unsupported" := by kernel_rfl

private def src_undeclaredSaved := "var sequence=[],pResolve,p=new Promise(function(a,b){foo=a;});sequence.push(1);p.then(function(){sequence.push(3);assert.sameValue(sequence.length,3);checkSequence(sequence);}).then($DONE,$DONE);Promise.resolve().then(function(){sequence.push(2);pResolve();});"
theorem undeclaredSaved : verdict true src_undeclaredSaved = "unsupported" := by kernel_rfl

private def src_dynamicReceiver := "var sequence=[],pResolve,p=new Promise(function(a,b){pResolve=a;});sequence.push(1);p.then(function(){sequence.push(3);assert.sameValue(sequence.length,3);checkSequence(sequence);}).then($DONE,$DONE);Promise.resolve().then(function(){sequence.push(2);pResolve.call(null);});"
theorem dynamicReceiver : verdict true src_dynamicReceiver = "unsupported" := by kernel_rfl

private def snapshot (src : String) : Option World := do
  let .ok ts := lexAll src | none
  let p ← parse false ts
  p.run false

theorem siblingWitness : (snapshot src_unhandledSibling).map (fun s =>
    ((view s.core.trace).log,(view s.core.trace).reports,s.core.tasks.unhandled)) =
    some ([120],[Async.undef],[1]) := by kernel_rfl

theorem strictModeOpposite : (snapshot src_strictOnly).map
    (fun s => (view s.core.trace).checks) = some false := by kernel_rfl

theorem writesBeforeThrow : (snapshot src_caught).map (fun s => (view s.core.trace).log) =
    some [120] := by kernel_rfl

theorem readsBeforeFirstCallback : (snapshot src_lookupBeforeRun).bind
    (fun s => s.journal.head?.map (fun e => (view e.prior).reads)) = some 2 := by kernel_rfl

end JsProof.Test262.AsyncPromiseReaction.Tests

#print axioms JsProof.Test262.AsyncPromiseReaction.Modes
#print axioms JsProof.Test262.AsyncPromiseReaction.globalValue
#print axioms JsProof.Test262.AsyncPromiseReaction.objectValue
#print axioms JsProof.Test262.AsyncPromiseReaction.Counter
#print axioms JsProof.Test262.AsyncPromiseReaction.Term
#print axioms JsProof.Test262.AsyncPromiseReaction.Probe
#print axioms JsProof.Test262.AsyncPromiseReaction.Diagnostic
#print axioms JsProof.Test262.AsyncPromiseReaction.Effect
#print axioms JsProof.Test262.AsyncPromiseReaction.Handler
#print axioms JsProof.Test262.AsyncPromiseReaction.Link
#print axioms JsProof.Test262.AsyncPromiseReaction.Action
#print axioms JsProof.Test262.AsyncPromiseReaction.Top
#print axioms JsProof.Test262.AsyncPromiseReaction.Program
#print axioms JsProof.Test262.AsyncPromiseReaction.Config
#print axioms JsProof.Test262.AsyncPromiseReaction.Program.config
#print axioms JsProof.Test262.AsyncPromiseReaction.Target
#print axioms JsProof.Test262.AsyncPromiseReaction.Reaction
#print axioms JsProof.Test262.AsyncPromiseReaction.Job
#print axioms JsProof.Test262.AsyncPromiseReaction.Frame
#print axioms JsProof.Test262.AsyncPromiseReaction.Event
#print axioms JsProof.Test262.AsyncPromiseReaction.Core
#print axioms JsProof.Test262.AsyncPromiseReaction.Entry
#print axioms JsProof.Test262.AsyncPromiseReaction.World
#print axioms JsProof.Test262.AsyncPromiseReaction.bindUndefined
#print axioms JsProof.Test262.AsyncPromiseReaction.invoke
#print axioms JsProof.Test262.AsyncPromiseReaction.Link.select
#print axioms JsProof.Test262.AsyncPromiseReaction.activation
#print axioms JsProof.Test262.AsyncPromiseReaction.one_argument
#print axioms JsProof.Test262.AsyncPromiseReaction.View
#print axioms JsProof.Test262.AsyncPromiseReaction.View.next
#print axioms JsProof.Test262.AsyncPromiseReaction.view
#print axioms JsProof.Test262.AsyncPromiseReaction.Core.note
#print axioms JsProof.Test262.AsyncPromiseReaction.extend
#print axioms JsProof.Test262.AsyncPromiseReaction.after_write
#print axioms JsProof.Test262.AsyncPromiseReaction.View.count
#print axioms JsProof.Test262.AsyncPromiseReaction.evaluate
#print axioms JsProof.Test262.AsyncPromiseReaction.test
#print axioms JsProof.Test262.AsyncPromiseReaction.receiver_iff
#print axioms JsProof.Test262.AsyncPromiseReaction.incoming_argument
#print axioms JsProof.Test262.AsyncPromiseReaction.Progress
#print axioms JsProof.Test262.AsyncPromiseReaction.scriptFrame
#print axioms JsProof.Test262.AsyncPromiseReaction.raise
#print axioms JsProof.Test262.AsyncPromiseReaction.effect
#print axioms JsProof.Test262.AsyncPromiseReaction.body
#print axioms JsProof.Test262.AsyncPromiseReaction.Core.alloc
#print axioms JsProof.Test262.AsyncPromiseReaction.Core.settle
#print axioms JsProof.Test262.AsyncPromiseReaction.Core.source
#print axioms JsProof.Test262.AsyncPromiseReaction.Core.sources
#print axioms JsProof.Test262.AsyncPromiseReaction.inspect
#print axioms JsProof.Test262.AsyncPromiseReaction.register
#print axioms JsProof.Test262.AsyncPromiseReaction.chain
#print axioms JsProof.Test262.AsyncPromiseReaction.advance
#print axioms JsProof.Test262.AsyncPromiseReaction.act
#print axioms JsProof.Test262.AsyncPromiseReaction.proceed
#print axioms JsProof.Test262.AsyncPromiseReaction.tick
#print axioms JsProof.Test262.AsyncPromiseReaction.top
#print axioms JsProof.Test262.AsyncPromiseReaction.Program.launch
#print axioms JsProof.Test262.AsyncPromiseReaction.respond
#print axioms JsProof.Test262.AsyncPromiseReaction.call
#print axioms JsProof.Test262.AsyncPromiseReaction.push
#print axioms JsProof.Test262.AsyncPromiseReaction.dispatch
#print axioms JsProof.Test262.AsyncPromiseReaction.pop
#print axioms JsProof.Test262.AsyncPromiseReaction.machine
#print axioms JsProof.Test262.AsyncPromiseReaction.Program.runWith
#print axioms JsProof.Test262.AsyncPromiseReaction.Program.run
#print axioms JsProof.Test262.AsyncPromiseReaction.dispatch_iff
#print axioms JsProof.Test262.AsyncPromiseReaction.missing
#print axioms JsProof.Test262.AsyncPromiseReaction.identity
#print axioms JsProof.Test262.AsyncPromiseReaction.thrower
#print axioms JsProof.Test262.AsyncPromiseReaction.append_then_throw
#print axioms JsProof.Test262.AsyncPromiseReaction.increment_then_throw
#print axioms JsProof.Test262.AsyncPromiseReaction.Segment
#print axioms JsProof.Test262.AsyncPromiseReaction.Segment.refl
#print axioms JsProof.Test262.AsyncPromiseReaction.Segment.trans
#print axioms JsProof.Test262.AsyncPromiseReaction.Segment.note
#print axioms JsProof.Test262.AsyncPromiseReaction.Segment.effect
#print axioms JsProof.Test262.AsyncPromiseReaction.Segment.body
#print axioms JsProof.Test262.AsyncPromiseReaction.Segment.alloc
#print axioms JsProof.Test262.AsyncPromiseReaction.Segment.settle
#print axioms JsProof.Test262.AsyncPromiseReaction.Segment.source
#print axioms JsProof.Test262.AsyncPromiseReaction.Segment.sources
#print axioms JsProof.Test262.AsyncPromiseReaction.Segment.getter
#print axioms JsProof.Test262.AsyncPromiseReaction.Segment.register
#print axioms JsProof.Test262.AsyncPromiseReaction.Segment.chain
#print axioms JsProof.Test262.AsyncPromiseReaction.Segment.tick
#print axioms JsProof.Test262.AsyncPromiseReaction.advance_iff
#print axioms JsProof.Test262.AsyncPromiseReaction.Segment.act
#print axioms JsProof.Test262.AsyncPromiseReaction.Segment.top
#print axioms JsProof.Test262.AsyncPromiseReaction.Segment.proceed
#print axioms JsProof.Test262.AsyncPromiseReaction.Segment.launch
#print axioms JsProof.Test262.AsyncPromiseReaction.Segment.respond
#print axioms JsProof.Test262.AsyncPromiseReaction.Segment.call
#print axioms JsProof.Test262.AsyncPromiseReaction.dispatched
#print axioms JsProof.Test262.AsyncPromiseReaction.registration_effect
#print axioms JsProof.Test262.AsyncPromiseReaction.Recorded
#print axioms JsProof.Test262.AsyncPromiseReaction.Recorded.single
#print axioms JsProof.Test262.AsyncPromiseReaction.Recorded.extendsLog
#print axioms JsProof.Test262.AsyncPromiseReaction.Journal
#print axioms JsProof.Test262.AsyncPromiseReaction.journal
#print axioms JsProof.Test262.AsyncPromiseReaction.changes
#print axioms JsProof.Test262.AsyncPromiseReaction.fifo
#print axioms JsProof.Test262.AsyncPromiseReaction.settled
#print axioms JsProof.Test262.AsyncPromiseReaction.resolved
#print axioms JsProof.Test262.AsyncPromiseReaction.tidy
#print axioms JsProof.Test262.AsyncPromiseReaction.World.complete
#print axioms JsProof.Test262.AsyncPromiseReaction.Program.verify
#print axioms JsProof.Test262.AsyncPromiseReaction.check
#print axioms JsProof.Test262.AsyncPromiseReaction.Ran
#print axioms JsProof.Test262.AsyncPromiseReaction.Success
#print axioms JsProof.Test262.AsyncPromiseReaction.run_iff
#print axioms JsProof.Test262.AsyncPromiseReaction.Ran.unique
#print axioms JsProof.Test262.AsyncPromiseReaction.Ran.replay
#print axioms JsProof.Test262.AsyncPromiseReaction.Ran.history
#print axioms JsProof.Test262.AsyncPromiseReaction.verify_iff
#print axioms JsProof.Test262.AsyncPromiseReaction.check_iff
#print axioms JsProof.Test262.AsyncPromiseReaction.all_resolved
#print axioms JsProof.Test262.AsyncPromiseReaction.empty
#print axioms JsProof.Test262.AsyncPromiseReaction.checks_stick
#print axioms JsProof.Test262.AsyncPromiseReaction.checked_prefix
#print axioms JsProof.Test262.AsyncPromiseReaction.Post
#print axioms JsProof.Test262.AsyncPromiseReaction.Success.post
#print axioms JsProof.Test262.AsyncPromiseReaction.unhandled
#print axioms JsProof.Test262.AsyncPromiseReaction.thrown_result
#print axioms JsProof.Test262.AsyncPromiseReaction.throws_after_increment
#print axioms JsProof.Test262.AsyncPromiseReaction.failure_persists
#print axioms JsProof.Test262.AsyncPromiseReaction.successful_receivers
#print axioms JsProof.Test262.AsyncPromiseReaction.Tokens
#print axioms JsProof.Test262.AsyncPromiseReaction.Reader
#print axioms JsProof.Test262.AsyncPromiseReaction.lexAll
#print axioms JsProof.Test262.AsyncPromiseReaction.Scope
#print axioms JsProof.Test262.AsyncPromiseReaction.counter
#print axioms JsProof.Test262.AsyncPromiseReaction.text
#print axioms JsProof.Test262.AsyncPromiseReaction.term
#print axioms JsProof.Test262.AsyncPromiseReaction.errorText
#print axioms JsProof.Test262.AsyncPromiseReaction.seqEffect
#print axioms JsProof.Test262.AsyncPromiseReaction.readEffect
#print axioms JsProof.Test262.AsyncPromiseReaction.handler
#print axioms JsProof.Test262.AsyncPromiseReaction.link
#print axioms JsProof.Test262.AsyncPromiseReaction.links
#print axioms JsProof.Test262.AsyncPromiseReaction.observations
#print axioms JsProof.Test262.AsyncPromiseReaction.expected
#print axioms JsProof.Test262.AsyncPromiseReaction.callOnObject
#print axioms JsProof.Test262.AsyncPromiseReaction.create
#print axioms JsProof.Test262.AsyncPromiseReaction.getterTest
#print axioms JsProof.Test262.AsyncPromiseReaction.siblings
#print axioms JsProof.Test262.AsyncPromiseReaction.Slot
#print axioms JsProof.Test262.AsyncPromiseReaction.sequenceScope
#print axioms JsProof.Test262.AsyncPromiseReaction.saved
#print axioms JsProof.Test262.AsyncPromiseReaction.readSlots
#print axioms JsProof.Test262.AsyncPromiseReaction.readAction
#print axioms JsProof.Test262.AsyncPromiseReaction.readTop
#print axioms JsProof.Test262.AsyncPromiseReaction.sequenceCase
#print axioms JsProof.Test262.AsyncPromiseReaction.readFile
#print axioms JsProof.Test262.AsyncPromiseReaction.parse
#print axioms JsProof.Test262.AsyncPromiseReaction.parse_iff
#print axioms JsProof.Test262.AsyncPromiseReaction.Pass
#print axioms JsProof.Test262.AsyncPromiseReaction.pass
#print axioms JsProof.Test262.AsyncPromiseReaction.Pass.checked
#print axioms JsProof.Test262.AsyncPromiseReaction.Pass.completed
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.sloppyOnly
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.strictOnly
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.arityZeroParameters
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.wrongArity
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.identityCase
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.throwerCase
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.wrongPolarity
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.twice
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.ordered
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.outOfOrder
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.twoByteLog
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.lookupBeforeRun
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.wrongLookup
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.caught
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.unhandledSibling
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.afterNotification
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.deferredSlot
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.wrongSequence
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.wrongLength
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.neverResolved
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.reentrantSubscription
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.modeHelperDenied
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.unrequestedHelper
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.extra
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.badComparison
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.localDirective
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.badKey
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.getterBreak
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.shadowPromise
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.shadowObject
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.shadowArguments
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.shadowExpectedThis
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.globalMutation
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.otherBinding
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.unknownParam
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.omittedReturn
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.callExpression
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.throwLine
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.sentinel
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.undeclaredSaved
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.dynamicReceiver
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.siblingWitness
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.strictModeOpposite
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.writesBeforeThrow
#print axioms JsProof.Test262.AsyncPromiseReaction.Tests.readsBeforeFirstCallback
