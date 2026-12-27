import Test262Reflexivity
import Test262AsyncPromiseDispatch
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPromiseDispatch.Tests

private def verdict (s : String) : String := Id.run do
  let .ok input := lexAll s | return "unsupported"
  let some f := parse input | return "unsupported"
  let some ran := f.run | return "blocked"
  let last := ran.last.batch
  if f.agrees ran then return "passed"
  if ran.call.pending && last.notices.isEmpty && last.ledger.queue.isEmpty then
    if let some (.pending [.inspect]) := last.ledger.lookup 0 then return "pending"
  if last.quiet && last.notices == [false] then
    if ran.call.aborted then return "abrupt"
    return "failed"
  if last.notices.isEmpty && last.verdict == some .assertion &&
      last.ledger.unhandled == [1] && last.ledger.queue.isEmpty then return "unhandled"
  return "inconclusive"

private def src_customOwner := "class Custom extends Promise{} let values=[1,2];let cresolveCallCount=0;let presolveCallCount=0;\nlet boundCustomResolve=Custom.resolve.bind(Custom);let boundPromiseResolve=Promise.resolve.bind(Promise);\nCustom.resolve=function(...args){cresolveCallCount+=1;return boundCustomResolve(...args);};\nPromise.resolve=function(...args){presolveCallCount+=1;return boundPromiseResolve(...args);};\nPromise.allSettled.call(Custom,values).then(()=>{assert.sameValue(presolveCallCount,0);\nassert.sameValue(cresolveCallCount,2);}).then($DONE,$DONE);"
theorem customOwner : verdict src_customOwner = "passed" := by kernel_rfl

private def src_nativeOwner := "class Custom extends Promise{} let values=[1,2];let cresolveCallCount=0;let presolveCallCount=0;\nlet boundCustomResolve=Custom.resolve.bind(Custom);let boundPromiseResolve=Promise.resolve.bind(Promise);\nCustom.resolve=function(...args){cresolveCallCount+=1;return boundCustomResolve(...args);};\nPromise.resolve=function(...args){presolveCallCount+=1;return boundPromiseResolve(...args);};\nPromise.allSettled.call(Promise,values).then(()=>{assert.sameValue(presolveCallCount,2);\nassert.sameValue(cresolveCallCount,0);}).then($DONE,$DONE);"
theorem nativeOwner : verdict src_nativeOwner = "passed" := by kernel_rfl

private def src_wrongOwner := "class Custom extends Promise{} let values=[1,2];let cresolveCallCount=0;let presolveCallCount=0;\nlet boundCustomResolve=Custom.resolve.bind(Custom);let boundPromiseResolve=Promise.resolve.bind(Promise);\nCustom.resolve=function(...args){cresolveCallCount+=1;return boundCustomResolve(...args);};\nPromise.resolve=function(...args){presolveCallCount+=1;return boundPromiseResolve(...args);};\nPromise.allSettled.call(Promise,values).then(()=>{assert.sameValue(presolveCallCount,0);\nassert.sameValue(cresolveCallCount,2);}).then($DONE,$DONE);"
theorem wrongOwner : verdict src_wrongOwner = "failed" := by kernel_rfl

private def src_getterEmpty := "let boundPromiseResolve=Promise.resolve.bind(Promise);let getCount=0;let callCount=0;\nObject.defineProperty(Promise,'resolve',{configurable:true,get(){getCount+=1;\nreturn function(...args){callCount+=1;return boundPromiseResolve(...args);};}});\nPromise.any([]).then(()=>{$DONE('unexpected');},({errors})=>{\nassert.sameValue(getCount,1);assert.sameValue(callCount,0);assert.sameValue(errors.length,0);}).then($DONE,$DONE);"
theorem getterEmpty : verdict src_getterEmpty = "passed" := by kernel_rfl

private def src_getterUnread := "let boundPromiseResolve=Promise.resolve.bind(Promise);let getCount=0;let callCount=0;\nObject.defineProperty(Promise,'resolve',{configurable:true,get(){getCount+=1;\nreturn function(...args){callCount+=1;return boundPromiseResolve(...args);};}});\nPromise.any([]).then(()=>{$DONE('unexpected');},({errors})=>{\nassert.sameValue(getCount,0);assert.sameValue(callCount,0);assert.sameValue(errors.length,0);}).then($DONE,$DONE);"
theorem getterUnread : verdict src_getterUnread = "failed" := by kernel_rfl

private def src_getterOrdered := "let promises=[Promise.reject(2),Promise.reject(1)];let boundPromiseResolve=Promise.resolve.bind(Promise);let getCount=0;let callCount=0;\nObject.defineProperty(Promise,'resolve',{configurable:true,get(){getCount+=1;\nreturn function(...args){callCount+=1;return boundPromiseResolve(...args);};}});\nPromise.any(promises).then(()=>{$DONE('unexpected');},({errors})=>{\nassert.sameValue(getCount,1);assert.sameValue(callCount,2);assert.sameValue(errors.length,2);}).then($DONE,$DONE);"
theorem getterOrdered : verdict src_getterOrdered = "passed" := by kernel_rfl

private def src_getterRepeated := "let promises=[Promise.reject(2),Promise.reject(1)];let boundPromiseResolve=Promise.resolve.bind(Promise);let getCount=0;let callCount=0;\nObject.defineProperty(Promise,'resolve',{configurable:true,get(){getCount+=1;\nreturn function(...args){callCount+=1;return boundPromiseResolve(...args);};}});\nPromise.any(promises).then(()=>{$DONE('unexpected');},({errors})=>{\nassert.sameValue(getCount,2);assert.sameValue(callCount,2);assert.sameValue(errors.length,2);}).then($DONE,$DONE);"
theorem getterRepeated : verdict src_getterRepeated = "failed" := by kernel_rfl

private def src_shortErrors := "let promises=[Promise.reject(2),Promise.reject(1)];let boundPromiseResolve=Promise.resolve.bind(Promise);let getCount=0;let callCount=0;\nObject.defineProperty(Promise,'resolve',{configurable:true,get(){getCount+=1;\nreturn function(...args){callCount+=1;return boundPromiseResolve(...args);};}});\nPromise.any(promises).then(()=>{$DONE('unexpected');},({errors})=>{\nassert.sameValue(getCount,1);assert.sameValue(callCount,2);assert.sameValue(errors.length,1);}).then($DONE,$DONE);"
theorem shortErrors : verdict src_shortErrors = "failed" := by kernel_rfl

private def src_numericSequence := "let values=[1,2,3];let callCount=0;let boundPromiseResolve=Promise.resolve.bind(Promise);\nPromise.resolve=function(...args){callCount+=1;return boundPromiseResolve(...args);};\nPromise.all(values).then(()=>{assert.sameValue(callCount,3);}).then($DONE,$DONE);"
theorem numericSequence : verdict src_numericSequence = "passed" := by kernel_rfl

private def src_numericMax := "let values=[9007199254740991,0,42];let callCount=0;let boundPromiseResolve=Promise.resolve.bind(Promise);\nPromise.resolve=function(...args){callCount+=1;return boundPromiseResolve(...args);};\nPromise.all(values).then(()=>{assert.sameValue(callCount,3);}).then($DONE,$DONE);"
theorem numericMax : verdict src_numericMax = "passed" := by kernel_rfl

private def src_emptyAll := "let values=[];let callCount=0;let boundPromiseResolve=Promise.resolve.bind(Promise);\nPromise.resolve=function(...args){callCount+=1;return boundPromiseResolve(...args);};\nPromise.all(values).then(()=>{assert.sameValue(callCount,0);}).then($DONE,$DONE);"
theorem emptyAll : verdict src_emptyAll = "passed" := by kernel_rfl

private def src_emptyRace := "let values=[];let callCount=0;let boundPromiseResolve=Promise.resolve.bind(Promise);\nPromise.resolve=function(...args){callCount+=1;return boundPromiseResolve(...args);};\nPromise.race(values).then(()=>{assert.sameValue(callCount,0);}).then($DONE,$DONE);"
theorem emptyRace : verdict src_emptyRace = "pending" := by kernel_rfl

private def src_emptyAny := "let values=[];let callCount=0;let boundPromiseResolve=Promise.resolve.bind(Promise);\nPromise.resolve=function(...args){callCount+=1;return boundPromiseResolve(...args);};\nPromise.any(values).then(()=>{assert.sameValue(callCount,0);}).then($DONE,$DONE);"
theorem emptyAny : verdict src_emptyAny = "failed" := by kernel_rfl

private def src_eachOwner := "let promises=[Promise.resolve(),Promise.resolve()];let callCount=0;\npromises.forEach(promise=>{let boundThen=promise.then.bind(promise);\npromise.then=function(...args){assert.sameValue(this,promises[callCount]);callCount+=1;return boundThen(...args);};});\nPromise.any(promises).then(()=>{assert.sameValue(callCount,2);}).then($DONE,$DONE);"
theorem eachOwner : verdict src_eachOwner = "passed" := by kernel_rfl

private def src_liveReceiver := "let boundPromiseResolve=Promise.resolve.bind(Promise);\nPromise.resolve=function(...args){assert.sameValue(args.length,1);assert.sameValue(this,Promise);\nreturn boundPromiseResolve(...args);}; Promise.any([0]).then(()=>$DONE(),$DONE);"
theorem liveReceiver : verdict src_liveReceiver = "passed" := by kernel_rfl

private def src_wrongArgumentCount := "let boundPromiseResolve=Promise.resolve.bind(Promise);\nPromise.resolve=function(...args){assert.sameValue(args.length,2);assert.sameValue(this,Promise);\nreturn boundPromiseResolve(...args);}; Promise.any([0]).then(()=>$DONE(),$DONE);"
theorem wrongArgumentCount : verdict src_wrongArgumentCount = "abrupt" := by kernel_rfl

private def src_handlerLength := "let promise=Promise.resolve();let boundThen=promise.then.bind(promise);let callCount=0;\npromise.then=function(resolver,rejectElement){assert.sameValue(this,promise);\nassert.sameValue(typeof resolver,'function');assert.sameValue(resolver.length,1);\nassert.sameValue(typeof rejectElement,'function');assert.sameValue(rejectElement.length,1,'expected 0');\ncallCount++;return boundThen(resolver,rejectElement);};\nPromise.any([promise]).then(()=>{assert.sameValue(callCount,1);$DONE();},$DONE);"
theorem handlerLength : verdict src_handlerLength = "passed" := by kernel_rfl

private def src_wrongHandlerLength := "let promise=Promise.resolve();let boundThen=promise.then.bind(promise);let callCount=0;\npromise.then=function(resolver,rejectElement){assert.sameValue(this,promise);\nassert.sameValue(typeof resolver,'function');assert.sameValue(resolver.length,1);\nassert.sameValue(typeof rejectElement,'function');assert.sameValue(rejectElement.length,0,'expected 0');\ncallCount++;return boundThen(resolver,rejectElement);};\nPromise.any([promise]).then(()=>{assert.sameValue(callCount,1);$DONE();},$DONE);"
theorem wrongHandlerLength : verdict src_wrongHandlerLength = "abrupt" := by kernel_rfl

private def src_unhandledChild := "let promise=Promise.resolve();let boundThen=promise.then.bind(promise);let callCount=0;\npromise.then=function(resolver,rejectElement){assert.sameValue(this,promise);\nassert.sameValue(typeof resolver,'function');assert.sameValue(resolver.length,1);\nassert.sameValue(typeof rejectElement,'function');assert.sameValue(rejectElement.length,1,'expected 0');\ncallCount++;return boundThen(resolver,rejectElement);};\nPromise.any([promise]).then(()=>{assert.sameValue(callCount,0);$DONE();},$DONE);"
theorem unhandledChild : verdict src_unhandledChild = "unhandled" := by kernel_rfl

private def src_unboundArgument := "let values=[1,2,3];let callCount=0;let boundPromiseResolve=Promise.resolve.bind(Promise);\nPromise.resolve=function(...args){callCount+=1;return boundPromiseResolve(args);};\nPromise.all(values).then(()=>{assert.sameValue(callCount,3);}).then($DONE,$DONE);"
theorem unboundArgument : verdict src_unboundArgument = "unsupported" := by kernel_rfl

private def src_boundWrong := "class Custom extends Promise{} let values=[1,2];let cresolveCallCount=0;let presolveCallCount=0;\nlet boundCustomResolve=Custom.resolve.bind(Promise);let boundPromiseResolve=Promise.resolve.bind(Promise);\nCustom.resolve=function(...args){cresolveCallCount+=1;return boundCustomResolve(...args);};\nPromise.resolve=function(...args){presolveCallCount+=1;return boundPromiseResolve(...args);};\nPromise.allSettled.call(Custom,values).then(()=>{assert.sameValue(presolveCallCount,0);\nassert.sameValue(cresolveCallCount,2);}).then($DONE,$DONE);"
theorem boundWrong : verdict src_boundWrong = "unsupported" := by kernel_rfl

private def src_spacedSpread := "let promises=[Promise.resolve(),Promise.resolve()];let callCount=0;\npromises.forEach(promise=>{let boundThen=promise.then.bind(promise);\npromise.then=function(. . . args){assert.sameValue(this,promises[callCount]);callCount+=1;return boundThen(. . . args);};});\nPromise.any(promises).then(()=>{assert.sameValue(callCount,2);}).then($DONE,$DONE);"
theorem spacedSpread : verdict src_spacedSpread = "unsupported" := by kernel_rfl

private def src_extraIndex := "let promises=[Promise.resolve(),Promise.resolve()];let callCount=0;\npromises.forEach(promise=>{let boundThen=promise.then.bind(promise);\npromise.then=function(...args){assert.sameValue(this,promises[0]);callCount+=1;return boundThen(...args);};});\nPromise.any(promises).then(()=>{assert.sameValue(callCount,2);}).then($DONE,$DONE);"
theorem extraIndex : verdict src_extraIndex = "unsupported" := by kernel_rfl

private def src_unusedObserver := "let values=[1,2,3];let callCount=0;let boundPromiseResolve=Promise.resolve.bind(Promise);\nPromise.resolve=function(...args){callCount+=1;return boundPromiseResolve(...args);};\nPromise.all(values).then(()=>{}).then($DONE,$DONE);"
theorem unusedObserver : verdict src_unusedObserver = "unsupported" := by kernel_rfl

private def src_returnLineBreak := "let boundPromiseResolve=Promise.resolve.bind(Promise);\nPromise.resolve=function(...args){assert.sameValue(args.length,1);assert.sameValue(this,Promise);\nreturn /*\n*/boundPromiseResolve(...args);}; Promise.any([0]).then(()=>$DONE(),$DONE);"
theorem returnLineBreak : verdict src_returnLineBreak = "unsupported" := by kernel_rfl

private def src_arrowLineBreak := "let promises=[Promise.resolve(),Promise.resolve()];let callCount=0;\npromises.forEach(promise\n=>{let boundThen=promise.then.bind(promise);\npromise.then=function(...args){assert.sameValue(this,promises[callCount]);callCount+=1;return boundThen(...args);};});\nPromise.any(promises).then(()=>{assert.sameValue(callCount,2);}).then($DONE,$DONE);"
theorem arrowLineBreak : verdict src_arrowLineBreak = "unsupported" := by kernel_rfl

private def src_postfixLineBreak := "let promise=Promise.resolve();let boundThen=promise.then.bind(promise);let callCount=0;\npromise.then=function(resolver,rejectElement){assert.sameValue(this,promise);\nassert.sameValue(typeof resolver,'function');assert.sameValue(resolver.length,1);\nassert.sameValue(typeof rejectElement,'function');assert.sameValue(rejectElement.length,1,'expected 0');\ncallCount\n++;return boundThen(resolver,rejectElement);};\nPromise.any([promise]).then(()=>{assert.sameValue(callCount,1);$DONE();},$DONE);"
theorem postfixLineBreak : verdict src_postfixLineBreak = "unsupported" := by kernel_rfl

private def src_sparseInput := "let values=[1,,3];let callCount=0;let boundPromiseResolve=Promise.resolve.bind(Promise);\nPromise.resolve=function(...args){callCount+=1;return boundPromiseResolve(...args);};\nPromise.all(values).then(()=>{assert.sameValue(callCount,3);}).then($DONE,$DONE);"
theorem sparseInput : verdict src_sparseInput = "unsupported" := by kernel_rfl

private def src_differentReceiver := "let promise=Promise.resolve();let boundThen=promise.then.bind(promise);let callCount=0;\npromise.then=function(resolver,rejectElement){assert.sameValue(this,Promise);\nassert.sameValue(typeof resolver,'function');assert.sameValue(resolver.length,1);\nassert.sameValue(typeof rejectElement,'function');assert.sameValue(rejectElement.length,1,'expected 0');\ncallCount++;return boundThen(resolver,rejectElement);};\nPromise.any([promise]).then(()=>{assert.sameValue(callCount,1);$DONE();},$DONE);"
theorem differentReceiver : verdict src_differentReceiver = "unsupported" := by kernel_rfl

private def src_triggerSideEffect := "let values=[1,2,3];let callCount=0;let boundPromiseResolve=Promise.resolve.bind(Promise);\nPromise.resolve=function(...args){callCount+=1;return boundPromiseResolve(...args);};\nPromise.all(values).then(()=>{assert.sameValue(callCount,3,$DONE());}).then($DONE,$DONE);"
theorem triggerSideEffect : verdict src_triggerSideEffect = "unsupported" := by kernel_rfl

private def src_earlyPrint := "let boundPromiseResolve=Promise.resolve.bind(Promise);\nPromise.resolve=function(...args){assert.sameValue(args.length,1);assert.sameValue(this,Promise);\nreturn boundPromiseResolve(...args);}; Promise.any([0]).then(()=>$DONE(),$DONE);\n$DONE();"
theorem earlyPrint : verdict src_earlyPrint = "unsupported" := by kernel_rfl

private def src_releaseProxy := "class Custom extends Promise{static get resolve(){return null;}} let values=[1,2];let cresolveCallCount=0;let presolveCallCount=0;\nlet boundCustomResolve=Custom.resolve.bind(Custom);let boundPromiseResolve=Promise.resolve.bind(Promise);\nCustom.resolve=function(...args){cresolveCallCount+=1;return boundCustomResolve(...args);};\nPromise.resolve=function(...args){presolveCallCount+=1;return boundPromiseResolve(...args);};\nPromise.allSettled.call(Custom,values).then(()=>{assert.sameValue(presolveCallCount,0);\nassert.sameValue(cresolveCallCount,2);}).then($DONE,$DONE);"
theorem releaseProxy : verdict src_releaseProxy = "unsupported" := by kernel_rfl

private def src_shadow := "let values=[1,2,3];let callCount=0;let boundPromiseResolve=Promise.resolve.bind(Promise);\nPromise.resolve=function(...args){callCount+=1;return boundPromiseResolve(...args);};\nPromise.all(values).then((callCount)=>{assert.sameValue(callCount,3);}).then($DONE,$DONE);"
theorem shadow : verdict src_shadow = "unsupported" := by kernel_rfl

end JsProof.Test262.AsyncPromiseDispatch.Tests

#print axioms JsProof.Test262.AsyncPromiseDispatch.Owner
#print axioms JsProof.Test262.AsyncPromiseDispatch.SourceValue
#print axioms JsProof.Test262.AsyncPromiseDispatch.Setup
#print axioms JsProof.Test262.AsyncPromiseDispatch.Setup.values
#print axioms JsProof.Test262.AsyncPromiseDispatch.Target
#print axioms JsProof.Test262.AsyncPromiseDispatch.Check
#print axioms JsProof.Test262.AsyncPromiseDispatch.Route
#print axioms JsProof.Test262.AsyncPromiseDispatch.File
#print axioms JsProof.Test262.AsyncPromiseDispatch.Counts
#print axioms JsProof.Test262.AsyncPromiseDispatch.Argument
#print axioms JsProof.Test262.AsyncPromiseDispatch.Handler
#print axioms JsProof.Test262.AsyncPromiseDispatch.handlers
#print axioms JsProof.Test262.AsyncPromiseDispatch.Handler.typeOf
#print axioms JsProof.Test262.AsyncPromiseDispatch.Handler.arity
#print axioms JsProof.Test262.AsyncPromiseDispatch.any_handlers
#print axioms JsProof.Test262.AsyncPromiseDispatch.isThenCount
#print axioms JsProof.Test262.AsyncPromiseDispatch.Counts.read
#print axioms JsProof.Test262.AsyncPromiseDispatch.Check.holds
#print axioms JsProof.Test262.AsyncPromiseDispatch.holdsAll
#print axioms JsProof.Test262.AsyncPromiseDispatch.holds_iff
#print axioms JsProof.Test262.AsyncPromiseDispatch.Intrinsic
#print axioms JsProof.Test262.AsyncPromiseDispatch.Frame
#print axioms JsProof.Test262.AsyncPromiseDispatch.Frame.enter
#print axioms JsProof.Test262.AsyncPromiseDispatch.Frame.call_eq
#print axioms JsProof.Test262.AsyncPromiseDispatch.Frame.receiver_fixed
#print axioms JsProof.Test262.AsyncPromiseDispatch.Frame.no_prefix
#print axioms JsProof.Test262.AsyncPromiseDispatch.explicitCall
#print axioms JsProof.Test262.AsyncPromiseDispatch.Target.enter
#print axioms JsProof.Test262.AsyncPromiseDispatch.explicit_receiver
#print axioms JsProof.Test262.AsyncPromiseDispatch.Target.owner
#print axioms JsProof.Test262.AsyncPromiseDispatch.Target.single
#print axioms JsProof.Test262.AsyncPromiseDispatch.Bound
#print axioms JsProof.Test262.AsyncPromiseDispatch.Method
#print axioms JsProof.Test262.AsyncPromiseDispatch.Descriptor
#print axioms JsProof.Test262.AsyncPromiseDispatch.Methods
#print axioms JsProof.Test262.AsyncPromiseDispatch.Methods.read
#print axioms JsProof.Test262.AsyncPromiseDispatch.Methods.capture
#print axioms JsProof.Test262.AsyncPromiseDispatch.install
#print axioms JsProof.Test262.AsyncPromiseDispatch.inherited
#print axioms JsProof.Test262.AsyncPromiseDispatch.own_precedes
#print axioms JsProof.Test262.AsyncPromiseDispatch.captured_before_write
#print axioms JsProof.Test262.AsyncPromiseDispatch.Cached
#print axioms JsProof.Test262.AsyncPromiseDispatch.canSelect
#print axioms JsProof.Test262.AsyncPromiseDispatch.cache
#print axioms JsProof.Test262.AsyncPromiseDispatch.Cached.initial
#print axioms JsProof.Test262.AsyncPromiseDispatch.Cached.wrapper
#print axioms JsProof.Test262.AsyncPromiseDispatch.Cached.delegate
#print axioms JsProof.Test262.AsyncPromiseDispatch.cached_forwards
#print axioms JsProof.Test262.AsyncPromiseDispatch.counted_getter
#print axioms JsProof.Test262.AsyncPromiseDispatch.numberValue
#print axioms JsProof.Test262.AsyncPromiseDispatch.fresh
#print axioms JsProof.Test262.AsyncPromiseDispatch.fresh_settled
#print axioms JsProof.Test262.AsyncPromiseDispatch.create
#print axioms JsProof.Test262.AsyncPromiseDispatch.materialize
#print axioms JsProof.Test262.AsyncPromiseDispatch.materialize_length
#print axioms JsProof.Test262.AsyncPromiseDispatch.resolve
#print axioms JsProof.Test262.AsyncPromiseDispatch.reuse
#print axioms JsProof.Test262.AsyncPromiseDispatch.new_number
#print axioms JsProof.Test262.AsyncPromiseDispatch.atSlot
#print axioms JsProof.Test262.AsyncPromiseDispatch.Context
#print axioms JsProof.Test262.AsyncPromiseDispatch.checksResolve
#print axioms JsProof.Test262.AsyncPromiseDispatch.checksThen
#print axioms JsProof.Test262.AsyncPromiseDispatch.then_comparison
#print axioms JsProof.Test262.AsyncPromiseDispatch.accepted
#print axioms JsProof.Test262.AsyncPromiseDispatch.accepted_iff
#print axioms JsProof.Test262.AsyncPromiseDispatch.delegateThen
#print axioms JsProof.Test262.AsyncPromiseDispatch.then_receiver
#print axioms JsProof.Test262.AsyncPromiseDispatch.subscribe
#print axioms JsProof.Test262.AsyncPromiseDispatch.enqueued
#print axioms JsProof.Test262.AsyncPromiseDispatch.increase
#print axioms JsProof.Test262.AsyncPromiseDispatch.increase_zero
#print axioms JsProof.Test262.AsyncPromiseDispatch.increase_join
#print axioms JsProof.Test262.AsyncPromiseDispatch.Counts.add
#print axioms JsProof.Test262.AsyncPromiseDispatch.Counts.add_zero
#print axioms JsProof.Test262.AsyncPromiseDispatch.Counts.add_join
#print axioms JsProof.Test262.AsyncPromiseDispatch.Cursor
#print axioms JsProof.Test262.AsyncPromiseDispatch.Cursor.next
#print axioms JsProof.Test262.AsyncPromiseDispatch.trial
#print axioms JsProof.Test262.AsyncPromiseDispatch.Sent
#print axioms JsProof.Test262.AsyncPromiseDispatch.trial_iff
#print axioms JsProof.Test262.AsyncPromiseDispatch.walk
#print axioms JsProof.Test262.AsyncPromiseDispatch.Registered
#print axioms JsProof.Test262.AsyncPromiseDispatch.walk_iff
#print axioms JsProof.Test262.AsyncPromiseDispatch.Registered.effects
#print axioms JsProof.Test262.AsyncPromiseDispatch.Registered.gets
#print axioms JsProof.Test262.AsyncPromiseDispatch.Registered.getter_calls
#print axioms JsProof.Test262.AsyncPromiseDispatch.Registered.custom_calls
#print axioms JsProof.Test262.AsyncPromiseDispatch.aggregate
#print axioms JsProof.Test262.AsyncPromiseDispatch.Route.reserve
#print axioms JsProof.Test262.AsyncPromiseDispatch.Route.subscribe
#print axioms JsProof.Test262.AsyncPromiseDispatch.Route.tail
#print axioms JsProof.Test262.AsyncPromiseDispatch.Context.begin
#print axioms JsProof.Test262.AsyncPromiseDispatch.Call
#print axioms JsProof.Test262.AsyncPromiseDispatch.Call.cursor
#print axioms JsProof.Test262.AsyncPromiseDispatch.Call.aborted
#print axioms JsProof.Test262.AsyncPromiseDispatch.File.begin
#print axioms JsProof.Test262.AsyncPromiseDispatch.File.Registers
#print axioms JsProof.Test262.AsyncPromiseDispatch.thenSome
#print axioms JsProof.Test262.AsyncPromiseDispatch.File.begin_iff
#print axioms JsProof.Test262.AsyncPromiseDispatch.File.Registers.counts
#print axioms JsProof.Test262.AsyncPromiseDispatch.Call.settle
#print axioms JsProof.Test262.AsyncPromiseDispatch.Loop
#print axioms JsProof.Test262.AsyncPromiseDispatch.Call.start
#print axioms JsProof.Test262.AsyncPromiseDispatch.Call.pending
#print axioms JsProof.Test262.AsyncPromiseDispatch.Call.plan
#print axioms JsProof.Test262.AsyncPromiseDispatch.Call.start_post
#print axioms JsProof.Test262.AsyncPromiseDispatch.empty_any
#print axioms JsProof.Test262.AsyncPromiseDispatch.empty_race
#print axioms JsProof.Test262.AsyncPromiseDispatch.element
#print axioms JsProof.Test262.AsyncPromiseDispatch.winner_retained
#print axioms JsProof.Test262.AsyncPromiseDispatch.reject_before_last
#print axioms JsProof.Test262.AsyncPromiseDispatch.reject_last
#print axioms JsProof.Test262.AsyncPromiseDispatch.Loop.put
#print axioms JsProof.Test262.AsyncPromiseDispatch.Route.observer
#print axioms JsProof.Test262.AsyncPromiseDispatch.File.decision
#print axioms JsProof.Test262.AsyncPromiseDispatch.File.decision_iff
#print axioms JsProof.Test262.AsyncPromiseDispatch.publish
#print axioms JsProof.Test262.AsyncPromiseDispatch.Loop.inspect
#print axioms JsProof.Test262.AsyncPromiseDispatch.hostNotice
#print axioms JsProof.Test262.AsyncPromiseDispatch.Loop.report
#print axioms JsProof.Test262.AsyncPromiseDispatch.Loop.shift
#print axioms JsProof.Test262.AsyncPromiseDispatch.perform
#print axioms JsProof.Test262.AsyncPromiseDispatch.advance
#print axioms JsProof.Test262.AsyncPromiseDispatch.advance_fifo
#print axioms JsProof.Test262.AsyncPromiseDispatch.drain
#print axioms JsProof.Test262.AsyncPromiseDispatch.Runs
#print axioms JsProof.Test262.AsyncPromiseDispatch.drain_iff
#print axioms JsProof.Test262.AsyncPromiseDispatch.Runs.append
#print axioms JsProof.Test262.AsyncPromiseDispatch.inspected
#print axioms JsProof.Test262.AsyncPromiseDispatch.reported
#print axioms JsProof.Test262.AsyncPromiseDispatch.item_step
#print axioms JsProof.Test262.AsyncPromiseDispatch.Runs.items
#print axioms JsProof.Test262.AsyncPromiseDispatch.Runs.finish_tail
#print axioms JsProof.Test262.AsyncPromiseDispatch.Runs.observed
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tokens
#print axioms JsProof.Test262.AsyncPromiseDispatch.Reader
#print axioms JsProof.Test262.AsyncPromiseDispatch.extra
#print axioms JsProof.Test262.AsyncPromiseDispatch.scan
#print axioms JsProof.Test262.AsyncPromiseDispatch.lexAll
#print axioms JsProof.Test262.AsyncPromiseDispatch.Scanned
#print axioms JsProof.Test262.AsyncPromiseDispatch.scan_sound
#print axioms JsProof.Test262.AsyncPromiseDispatch.declaration
#print axioms JsProof.Test262.AsyncPromiseDispatch.counter
#print axioms JsProof.Test262.AsyncPromiseDispatch.increment
#print axioms JsProof.Test262.AsyncPromiseDispatch.returning
#print axioms JsProof.Test262.AsyncPromiseDispatch.arrow
#print axioms JsProof.Test262.AsyncPromiseDispatch.zeroArgs
#print axioms JsProof.Test262.AsyncPromiseDispatch.spread
#print axioms JsProof.Test262.AsyncPromiseDispatch.beginFunction
#print axioms JsProof.Test262.AsyncPromiseDispatch.boundCall
#print axioms JsProof.Test262.AsyncPromiseDispatch.save
#print axioms JsProof.Test262.AsyncPromiseDispatch.assertSame
#print axioms JsProof.Test262.AsyncPromiseDispatch.endAssert
#print axioms JsProof.Test262.AsyncPromiseDispatch.lengthTest
#print axioms JsProof.Test262.AsyncPromiseDispatch.item
#print axioms JsProof.Test262.AsyncPromiseDispatch.entries
#print axioms JsProof.Test262.AsyncPromiseDispatch.array
#print axioms JsProof.Test262.AsyncPromiseDispatch.boundPromise
#print axioms JsProof.Test262.AsyncPromiseDispatch.boundThen
#print axioms JsProof.Test262.AsyncPromiseDispatch.assign
#print axioms JsProof.Test262.AsyncPromiseDispatch.countCalls
#print axioms JsProof.Test262.AsyncPromiseDispatch.numbered
#print axioms JsProof.Test262.AsyncPromiseDispatch.getter
#print axioms JsProof.Test262.AsyncPromiseDispatch.eachPromise
#print axioms JsProof.Test262.AsyncPromiseDispatch.functionTest
#print axioms JsProof.Test262.AsyncPromiseDispatch.thenProbe
#print axioms JsProof.Test262.AsyncPromiseDispatch.resolveProbe
#print axioms JsProof.Test262.AsyncPromiseDispatch.comparator
#print axioms JsProof.Test262.AsyncPromiseDispatch.observeCounts
#print axioms JsProof.Test262.AsyncPromiseDispatch.finalThen
#print axioms JsProof.Test262.AsyncPromiseDispatch.listener
#print axioms JsProof.Test262.AsyncPromiseDispatch.selected
#print axioms JsProof.Test262.AsyncPromiseDispatch.numberedClient
#print axioms JsProof.Test262.AsyncPromiseDispatch.nativeAny
#print axioms JsProof.Test262.AsyncPromiseDispatch.parse
#print axioms JsProof.Test262.AsyncPromiseDispatch.parse_unique
#print axioms JsProof.Test262.AsyncPromiseDispatch.SourceValue.outcome
#print axioms JsProof.Test262.AsyncPromiseDispatch.Setup.outcomes
#print axioms JsProof.Test262.AsyncPromiseDispatch.firstOf
#print axioms JsProof.Test262.AsyncPromiseDispatch.expected
#print axioms JsProof.Test262.AsyncPromiseDispatch.all_rejected
#print axioms JsProof.Test262.AsyncPromiseDispatch.first_wins
#print axioms JsProof.Test262.AsyncPromiseDispatch.ResultView
#print axioms JsProof.Test262.AsyncPromiseDispatch.File.run
#print axioms JsProof.Test262.AsyncPromiseDispatch.File.Execution
#print axioms JsProof.Test262.AsyncPromiseDispatch.File.run_iff
#print axioms JsProof.Test262.AsyncPromiseDispatch.File.Execution.unique
#print axioms JsProof.Test262.AsyncPromiseDispatch.File.observed
#print axioms JsProof.Test262.AsyncPromiseDispatch.File.agrees
#print axioms JsProof.Test262.AsyncPromiseDispatch.File.Valid
#print axioms JsProof.Test262.AsyncPromiseDispatch.File.agrees_iff
#print axioms JsProof.Test262.AsyncPromiseDispatch.File.Success
#print axioms JsProof.Test262.AsyncPromiseDispatch.File.check
#print axioms JsProof.Test262.AsyncPromiseDispatch.File.check_iff
#print axioms JsProof.Test262.AsyncPromiseDispatch.File.Tested
#print axioms JsProof.Test262.AsyncPromiseDispatch.File.Registers.tested
#print axioms JsProof.Test262.AsyncPromiseDispatch.File.Post
#print axioms JsProof.Test262.AsyncPromiseDispatch.File.Success.post
#print axioms JsProof.Test262.AsyncPromiseDispatch.Pass
#print axioms JsProof.Test262.AsyncPromiseDispatch.pass
#print axioms JsProof.Test262.AsyncPromiseDispatch.Pass.checked
#print axioms JsProof.Test262.AsyncPromiseDispatch.Pass.completed
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.customOwner
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.nativeOwner
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.wrongOwner
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.getterEmpty
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.getterUnread
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.getterOrdered
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.getterRepeated
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.shortErrors
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.numericSequence
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.numericMax
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.emptyAll
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.emptyRace
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.emptyAny
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.eachOwner
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.liveReceiver
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.wrongArgumentCount
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.handlerLength
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.wrongHandlerLength
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.unhandledChild
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.unboundArgument
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.boundWrong
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.spacedSpread
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.extraIndex
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.unusedObserver
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.returnLineBreak
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.arrowLineBreak
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.postfixLineBreak
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.sparseInput
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.differentReceiver
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.triggerSideEffect
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.earlyPrint
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.releaseProxy
#print axioms JsProof.Test262.AsyncPromiseDispatch.Tests.shadow
