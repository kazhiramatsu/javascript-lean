import Test262Reflexivity
import Test262AsyncPromiseInvoke
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPromiseInvoke.Tests

private def verdict (s : String) : String := Id.run do
  let .ok input := lexAll s | return "unsupported"
  let some f := parse input | return "unsupported"
  let some last := f.run | return "blocked"
  if last.complete then return "passed"
  if last.quiet && last.notices == [false] && last.verdict == some .assertion then
    return "failed"
  if last.notices.isEmpty && last.verdict == some .assertion &&
      last.ledger.unhandled == [1] && last.ledger.queue.isEmpty then return "unhandled"
  return "inconclusive"

private def src_unchanged := "let error=new Test262Error();let nextCount=0;let returnCount=0;\nlet iter={ [Symbol.iterator](){return {\nnext(){nextCount+=1;return {value:null,done:false};},\nreturn(){returnCount+=1;}\n};}};\nPromise.resolve=function(){throw error;};\nPromise.any(iter).then(()=>{$DONE('wrong');},(reason)=>{\nassert.sameValue(nextCount,1);assert.sameValue(returnCount,1);assert.sameValue(reason,error);\n}).then($DONE,$DONE);"
theorem unchanged : verdict src_unchanged = "passed" := by kernel_rfl

private def src_throwsRetains := "let error=new Test262Error();let nextCount=0;let returnCount=0;\nlet iter={ [Symbol.iterator](){return {\nnext(){nextCount+=1;return {value:null,done:false};},\nreturn(){returnCount+=1;throw new Test262Error('cleanup');}\n};}};\nPromise.resolve=function(){throw error;};\nPromise.any(iter).then(()=>{$DONE('wrong');},(reason)=>{\nassert.sameValue(nextCount,1);assert.sameValue(returnCount,1);assert.sameValue(reason,error);\n}).then($DONE,$DONE);"
theorem throwsRetains : verdict src_throwsRetains = "passed" := by kernel_rfl

private def src_getterRetains := "let error=new Test262Error();let nextCount=0;let returnCount=0;\nlet iter={ [Symbol.iterator](){return {\nnext(){nextCount+=1;return {value:null,done:false};},\nget return(){throw new Test262Error('cleanup');}\n};}};\nPromise.resolve=function(){throw error;};\nPromise.any(iter).then(()=>{$DONE('wrong');},(reason)=>{\nassert.sameValue(nextCount,1);assert.sameValue(returnCount,0);assert.sameValue(reason,error);\n}).then($DONE,$DONE);"
theorem getterRetains : verdict src_getterRetains = "passed" := by kernel_rfl

private def src_earlyPreserves := "let error=new Test262Error();let nextCount=0;let returnCount=0;\nlet iter={ [Symbol.iterator](){return {\nnext(){nextCount+=1;return {value:null,done:false};},\nreturn(){returnCount+=1;}\n};}};\nObject.defineProperty(Promise,'resolve',{get(){throw error;}});\nPromise.any(iter).then(()=>{$DONE('wrong');},(reason)=>{\nassert.sameValue(nextCount,0);assert.sameValue(returnCount,0);assert.sameValue(reason,error);\n}).then($DONE,$DONE);"
theorem earlyPreserves : verdict src_earlyPreserves = "passed" := by kernel_rfl

private def src_incorrectCount := "let error=new Test262Error();let nextCount=0;let returnCount=0;\nlet iter={ [Symbol.iterator](){return {\nnext(){nextCount+=1;return {value:null,done:false};},\nreturn(){returnCount+=1;}\n};}};\nPromise.resolve=function(){throw error;};\nPromise.any(iter).then(()=>{$DONE('wrong');},(reason)=>{\nassert.sameValue(nextCount,1);assert.sameValue(returnCount,0);assert.sameValue(reason,error);\n}).then($DONE,$DONE);"
theorem incorrectCount : verdict src_incorrectCount = "failed" := by kernel_rfl

private def src_incorrectAdvance := "let error=new Test262Error();let nextCount=0;let returnCount=0;\nlet iter={ [Symbol.iterator](){return {\nnext(){nextCount+=1;return {value:null,done:false};},\nreturn(){returnCount+=1;}\n};}};\nPromise.resolve=function(){throw error;};\nPromise.any(iter).then(()=>{$DONE('wrong');},(reason)=>{\nassert.sameValue(nextCount,2);assert.sameValue(returnCount,1);assert.sameValue(reason,error);\n}).then($DONE,$DONE);"
theorem incorrectAdvance : verdict src_incorrectAdvance = "failed" := by kernel_rfl

private def src_incorrectRecord := "const iter={ get [Symbol.iterator](){throw new Test262Error('unreachable');},};\nconst resolveError={name:'saved'};\nObject.defineProperty(Promise,\"resolve\",{get(){throw resolveError;},});\nPromise.race(iter).then(()=>{$DONE('unexpected');},reason=>{assert(reason instanceof TypeError);}).then($DONE,$DONE);"
theorem incorrectRecord : verdict src_incorrectRecord = "failed" := by kernel_rfl

private def src_incorrectInline := "let error=new Test262Error();Promise.resolve=function(){throw error;};\nPromise.all([1]).then(()=>{$DONE('unexpected');},(reason)=>{assert(reason instanceof TypeError);$DONE();});"
theorem incorrectInline : verdict src_incorrectInline = "unhandled" := by kernel_rfl

private def src_inlineCall := "let error=new Test262Error();Promise.resolve=function(){throw error;};\nPromise.all([1]).then(()=>{$DONE('unexpected');},(reason)=>{assert.sameValue(reason,error);$DONE();});"
theorem inlineCall : verdict src_inlineCall = "passed" := by kernel_rfl

private def src_recordIdentity := "const iter={ get [Symbol.iterator](){throw new Test262Error('unreachable');},};\nconst resolveError={name:'saved'};\nObject.defineProperty(Promise,\"resolve\",{get(){throw resolveError;},});\nPromise.race(iter).then(()=>{$DONE('unexpected');},reason=>{assert.sameValue(reason,resolveError);}).then($DONE,$DONE);"
theorem recordIdentity : verdict src_recordIdentity = "passed" := by kernel_rfl

private def src_nativeStatus := "var promise=new Promise(function(){});var error=new Test262Error();\nObject.defineProperty(promise,\"then\",{get(){throw error;}});\nPromise.allSettled([promise]).then(function(){throw new Test262Error();},\nfunction(reason){if(reason!==error){throw new Test262Error();}}).then($DONE,$DONE);"
theorem nativeStatus : verdict src_nativeStatus = "passed" := by kernel_rfl

private def src_wrapperPreserves := "var err=new Test262Error(); var CustomPromise=function(executor){return new Promise(executor);};\nCustomPromise.resolve=function(){throw err;};Promise.any.call(CustomPromise,[1]).then(function(){\nthrow new Test262Error();},function(reason){assert.sameValue(reason,err);$DONE();});"
theorem wrapperPreserves : verdict src_wrapperPreserves = "passed" := by kernel_rfl

private def src_nonCallable := "const iter={ get [Symbol.iterator](){throw new Test262Error('unreachable');},};\nPromise.resolve=null;\nPromise.race(iter).then(()=>{$DONE('unexpected');},reason=>{assert(reason instanceof TypeError);}).then($DONE,$DONE);"
theorem nonCallable : verdict src_nonCallable = "passed" := by kernel_rfl

private def src_shadow := "let error=new Test262Error();Promise.resolve=function(){throw error;};\nPromise.all([1]).then(()=>{$DONE('unexpected');},(error)=>{assert.sameValue(error,error);}).then($DONE,$DONE);"
theorem shadow : verdict src_shadow = "unsupported" := by kernel_rfl

private def src_splitThrow := "let error=new Test262Error();Promise.resolve=function(){throw /*\n*/error;};\nPromise.all([1]).then(()=>{$DONE('unexpected');},(reason)=>{assert.sameValue(reason,error);}).then($DONE,$DONE);"
theorem splitThrow : verdict src_splitThrow = "unsupported" := by kernel_rfl

private def src_splitArrow := "let error=new Test262Error();Promise.resolve=function(){throw error;};\nPromise.all([1]).then(()=>{$DONE('unexpected');},(reason)\n=>{assert.sameValue(reason,error);}).then($DONE,$DONE);"
theorem splitArrow : verdict src_splitArrow = "unsupported" := by kernel_rfl

private def src_splitInequality := "var promise=new Promise(function(){});var error=new Test262Error();\nObject.defineProperty(promise,\"then\",{get(){throw error;}});\nPromise.allSettled([promise]).then(function(){throw new Test262Error();},\nfunction(reason){if(reason! ==error){throw new Test262Error();}}).then($DONE,$DONE);"
theorem splitInequality : verdict src_splitInequality = "unsupported" := by kernel_rfl

private def src_splitReturn := "var err=new Test262Error(); var CustomPromise=function(executor){return\nnew Promise(executor);};\nCustomPromise.resolve=function(){throw err;};Promise.any.call(CustomPromise,[1]).then(function(){\nthrow new Test262Error();},function(reason){assert.sameValue(reason,err);$DONE();});"
theorem splitReturn : verdict src_splitReturn = "unsupported" := by kernel_rfl

private def src_omittedExecutor := "var err=new Test262Error(); var CustomPromise=function(executor){return new Promise(function(){});};\nCustomPromise.resolve=function(){throw err;};Promise.any.call(CustomPromise,[1]).then(function(){\nthrow new Test262Error();},function(reason){assert.sameValue(reason,err);$DONE();});"
theorem omittedExecutor : verdict src_omittedExecutor = "unsupported" := by kernel_rfl

private def src_emptyListener := "let error=new Test262Error();Promise.resolve=function(){throw error;};\nPromise.all([1]).then(()=>{$DONE('unexpected');},(reason)=>{}).then($DONE,$DONE);"
theorem emptyListener : verdict src_emptyListener = "unsupported" := by kernel_rfl

private def src_ignoredTail := "let error=new Test262Error();Promise.resolve=function(){throw error;};\nPromise.all([1]).then(()=>{$DONE('unexpected');},(reason)=>{assert.sameValue(reason,error);}).then($DONE,$DONE);\n$DONE();"
theorem ignoredTail : verdict src_ignoredTail = "unsupported" := by kernel_rfl

private def src_extraInspector := "let error=new Test262Error();Promise.resolve=function(){throw error;};\nPromise.all([1]).then(()=>{$DONE('unexpected');},(reason)=>{assert.sameValue(reason,error);}).then($DONE,()=>{});"
theorem extraInspector : verdict src_extraInspector = "unsupported" := by kernel_rfl

private def src_undeclared := "let error=new Test262Error();Promise.resolve=function(){throw error;};\nPromise.all([1]).then(()=>{$DONE('unexpected');},(reason)=>{assert.sameValue(returnCount,0);}).then($DONE,$DONE);"
theorem undeclared : verdict src_undeclared = "unsupported" := by kernel_rfl

private def src_unmodeledResolve := "let error=new Test262Error();let nextCount=0;let returnCount=0;\nlet iter={ [Symbol.iterator](){return {\nnext(){nextCount+=1;return {value:null,done:false};},\nreturn(){returnCount+=1;}\n};}};\nPromise.resolve=function(){return Promise.resolve();};\nPromise.any(iter).then(()=>{$DONE('wrong');},(reason)=>{\nassert.sameValue(nextCount,1);assert.sameValue(returnCount,1);assert.sameValue(reason,error);\n}).then($DONE,$DONE);"
theorem unmodeledResolve : verdict src_unmodeledResolve = "unsupported" := by kernel_rfl

private def src_nonNativeStatus := "var promise={};var error=new Test262Error();\nObject.defineProperty(promise,\"then\",{get(){throw error;}});\nPromise.allSettled([promise]).then(function(){throw new Test262Error();},\nfunction(reason){if(reason!==error){throw new Test262Error();}}).then($DONE,$DONE);"
theorem nonNativeStatus : verdict src_nonNativeStatus = "unsupported" := by kernel_rfl

private def src_fakeIterator := "let error=new Test262Error();let nextCount=0;let returnCount=0;\nlet iter={ [Symbol.asyncIterator](){return {\nnext(){nextCount+=1;return {value:null,done:false};},\nreturn(){returnCount+=1;}\n};}};\nPromise.resolve=function(){throw error;};\nPromise.any(iter).then(()=>{$DONE('wrong');},(reason)=>{\nassert.sameValue(nextCount,1);assert.sameValue(returnCount,1);assert.sameValue(reason,error);\n}).then($DONE,$DONE);"
theorem fakeIterator : verdict src_fakeIterator = "unsupported" := by kernel_rfl

end JsProof.Test262.AsyncPromiseInvoke.Tests

#print axioms JsProof.Test262.AsyncPromiseInvoke.Receiver
#print axioms JsProof.Test262.AsyncPromiseInvoke.Reason
#print axioms JsProof.Test262.AsyncPromiseInvoke.State
#print axioms JsProof.Test262.AsyncPromiseInvoke.Value
#print axioms JsProof.Test262.AsyncPromiseInvoke.Closing
#print axioms JsProof.Test262.AsyncPromiseInvoke.Input
#print axioms JsProof.Test262.AsyncPromiseInvoke.Resolve
#print axioms JsProof.Test262.AsyncPromiseInvoke.Then
#print axioms JsProof.Test262.AsyncPromiseInvoke.Invocation
#print axioms JsProof.Test262.AsyncPromiseInvoke.Stage
#print axioms JsProof.Test262.AsyncPromiseInvoke.Failure
#print axioms JsProof.Test262.AsyncPromiseInvoke.Assertion
#print axioms JsProof.Test262.AsyncPromiseInvoke.Unexpected
#print axioms JsProof.Test262.AsyncPromiseInvoke.Route
#print axioms JsProof.Test262.AsyncPromiseInvoke.File
#print axioms JsProof.Test262.AsyncPromiseInvoke.Cleanup
#print axioms JsProof.Test262.AsyncPromiseInvoke.Closing.perform
#print axioms JsProof.Test262.AsyncPromiseInvoke.afterCleanup
#print axioms JsProof.Test262.AsyncPromiseInvoke.close
#print axioms JsProof.Test262.AsyncPromiseInvoke.prior_throw
#print axioms JsProof.Test262.AsyncPromiseInvoke.normal_primitive
#print axioms JsProof.Test262.AsyncPromiseInvoke.normal_throw
#print axioms JsProof.Test262.AsyncPromiseInvoke.Closing.called
#print axioms JsProof.Test262.AsyncPromiseInvoke.close_effects
#print axioms JsProof.Test262.AsyncPromiseInvoke.iterator_close
#print axioms JsProof.Test262.AsyncPromiseInvoke.Capability
#print axioms JsProof.Test262.AsyncPromiseInvoke.Receiver.construct
#print axioms JsProof.Test262.AsyncPromiseInvoke.Receiver.owner
#print axioms JsProof.Test262.AsyncPromiseInvoke.Receiver.native_result
#print axioms JsProof.Test262.AsyncPromiseInvoke.Callable
#print axioms JsProof.Test262.AsyncPromiseInvoke.getResolve
#print axioms JsProof.Test262.AsyncPromiseInvoke.Open
#print axioms JsProof.Test262.AsyncPromiseInvoke.getIterator
#print axioms JsProof.Test262.AsyncPromiseInvoke.Open.before
#print axioms JsProof.Test262.AsyncPromiseInvoke.attempt
#print axioms JsProof.Test262.AsyncPromiseInvoke.same_promise
#print axioms JsProof.Test262.AsyncPromiseInvoke.follow
#print axioms JsProof.Test262.AsyncPromiseInvoke.follow_eq
#print axioms JsProof.Test262.AsyncPromiseInvoke.firstFailure
#print axioms JsProof.Test262.AsyncPromiseInvoke.Failed
#print axioms JsProof.Test262.AsyncPromiseInvoke.firstFailure_iff
#print axioms JsProof.Test262.AsyncPromiseInvoke.Failed.unique
#print axioms JsProof.Test262.AsyncPromiseInvoke.before_iterator
#print axioms JsProof.Test262.AsyncPromiseInvoke.attempt_counts
#print axioms JsProof.Test262.AsyncPromiseInvoke.completed_step
#print axioms JsProof.Test262.AsyncPromiseInvoke.Reason.value
#print axioms JsProof.Test262.AsyncPromiseInvoke.Reason.injective
#print axioms JsProof.Test262.AsyncPromiseInvoke.Assertion.holds
#print axioms JsProof.Test262.AsyncPromiseInvoke.same_saved
#print axioms JsProof.Test262.AsyncPromiseInvoke.strict_saved
#print axioms JsProof.Test262.AsyncPromiseInvoke.accepts
#print axioms JsProof.Test262.AsyncPromiseInvoke.accepts_iff
#print axioms JsProof.Test262.AsyncPromiseInvoke.Route.initial
#print axioms JsProof.Test262.AsyncPromiseInvoke.Route.rejected
#print axioms JsProof.Test262.AsyncPromiseInvoke.Route.subscribe
#print axioms JsProof.Test262.AsyncPromiseInvoke.Route.start
#print axioms JsProof.Test262.AsyncPromiseInvoke.Route.waiting
#print axioms JsProof.Test262.AsyncPromiseInvoke.rejected_before_then
#print axioms JsProof.Test262.AsyncPromiseInvoke.starts
#print axioms JsProof.Test262.AsyncPromiseInvoke.publish
#print axioms JsProof.Test262.AsyncPromiseInvoke.inspect
#print axioms JsProof.Test262.AsyncPromiseInvoke.inspect_waiting
#print axioms JsProof.Test262.AsyncPromiseInvoke.Route.finish
#print axioms JsProof.Test262.AsyncPromiseInvoke.File.runRejection
#print axioms JsProof.Test262.AsyncPromiseInvoke.File.run
#print axioms JsProof.Test262.AsyncPromiseInvoke.File.check
#print axioms JsProof.Test262.AsyncPromiseInvoke.Route.last
#print axioms JsProof.Test262.AsyncPromiseInvoke.Route.verified
#print axioms JsProof.Test262.AsyncPromiseInvoke.Route.final_payload
#print axioms JsProof.Test262.AsyncPromiseInvoke.inline_assertion
#print axioms JsProof.Test262.AsyncPromiseInvoke.chained_assertion
#print axioms JsProof.Test262.AsyncPromiseInvoke.File.runRejection_eq
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tokens
#print axioms JsProof.Test262.AsyncPromiseInvoke.Reader
#print axioms JsProof.Test262.AsyncPromiseInvoke.extra
#print axioms JsProof.Test262.AsyncPromiseInvoke.scan
#print axioms JsProof.Test262.AsyncPromiseInvoke.lexAll
#print axioms JsProof.Test262.AsyncPromiseInvoke.Scope
#print axioms JsProof.Test262.AsyncPromiseInvoke.comma
#print axioms JsProof.Test262.AsyncPromiseInvoke.namedError
#print axioms JsProof.Test262.AsyncPromiseInvoke.newPromise
#print axioms JsProof.Test262.AsyncPromiseInvoke.throwRef
#print axioms JsProof.Test262.AsyncPromiseInvoke.throwTest
#print axioms JsProof.Test262.AsyncPromiseInvoke.declaration
#print axioms JsProof.Test262.AsyncPromiseInvoke.access
#print axioms JsProof.Test262.AsyncPromiseInvoke.returnExpr
#print axioms JsProof.Test262.AsyncPromiseInvoke.returnHandler
#print axioms JsProof.Test262.AsyncPromiseInvoke.iteratorStep
#print axioms JsProof.Test262.AsyncPromiseInvoke.withIterator
#print axioms JsProof.Test262.AsyncPromiseInvoke.nonCallable
#print axioms JsProof.Test262.AsyncPromiseInvoke.poisoned
#print axioms JsProof.Test262.AsyncPromiseInvoke.wrapper
#print axioms JsProof.Test262.AsyncPromiseInvoke.poisonedPromise
#print axioms JsProof.Test262.AsyncPromiseInvoke.saved
#print axioms JsProof.Test262.AsyncPromiseInvoke.preamble
#print axioms JsProof.Test262.AsyncPromiseInvoke.argument
#print axioms JsProof.Test262.AsyncPromiseInvoke.combinator
#print axioms JsProof.Test262.AsyncPromiseInvoke.unexpected
#print axioms JsProof.Test262.AsyncPromiseInvoke.handler
#print axioms JsProof.Test262.AsyncPromiseInvoke.outer
#print axioms JsProof.Test262.AsyncPromiseInvoke.assertion
#print axioms JsProof.Test262.AsyncPromiseInvoke.rest
#print axioms JsProof.Test262.AsyncPromiseInvoke.parse
#print axioms JsProof.Test262.AsyncPromiseInvoke.File.Execution
#print axioms JsProof.Test262.AsyncPromiseInvoke.File.Success
#print axioms JsProof.Test262.AsyncPromiseInvoke.File.run_iff
#print axioms JsProof.Test262.AsyncPromiseInvoke.File.Execution.unique
#print axioms JsProof.Test262.AsyncPromiseInvoke.File.check_iff
#print axioms JsProof.Test262.AsyncPromiseInvoke.File.check_failure
#print axioms JsProof.Test262.AsyncPromiseInvoke.File.accepted_iff
#print axioms JsProof.Test262.AsyncPromiseInvoke.Route.waiting_post
#print axioms JsProof.Test262.AsyncPromiseInvoke.File.Execution.expected
#print axioms JsProof.Test262.AsyncPromiseInvoke.File.Post
#print axioms JsProof.Test262.AsyncPromiseInvoke.File.Success.post
#print axioms JsProof.Test262.AsyncPromiseInvoke.File.Success.after_step
#print axioms JsProof.Test262.AsyncPromiseInvoke.Pass
#print axioms JsProof.Test262.AsyncPromiseInvoke.pass
#print axioms JsProof.Test262.AsyncPromiseInvoke.Pass.checked
#print axioms JsProof.Test262.AsyncPromiseInvoke.Pass.completed
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.unchanged
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.throwsRetains
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.getterRetains
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.earlyPreserves
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.incorrectCount
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.incorrectAdvance
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.incorrectRecord
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.incorrectInline
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.inlineCall
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.recordIdentity
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.nativeStatus
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.wrapperPreserves
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.nonCallable
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.shadow
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.splitThrow
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.splitArrow
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.splitInequality
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.splitReturn
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.omittedExecutor
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.emptyListener
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.ignoredTail
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.extraInspector
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.undeclared
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.unmodeledResolve
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.nonNativeStatus
#print axioms JsProof.Test262.AsyncPromiseInvoke.Tests.fakeIterator
