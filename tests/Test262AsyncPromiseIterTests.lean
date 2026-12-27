import Test262Reflexivity
import Test262AsyncPromiseIter
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncPromiseIter.Tests

private def verdict (s : String) : String := Id.run do
  let .ok input := lexAll s | return "unsupported"
  let some f := parse input | return "unsupported"
  let some last := f.run | return "blocked"
  if last.complete then return "passed"
  if last.quiet && last.notices == [false,true] && last.verdict == some .complaint then
    return "double"
  if last.quiet && last.notices == [false] && last.verdict == some .assertion then
    return "failed"
  if last.inspected.isNone && last.ledger.queue.isEmpty && last.notices.isEmpty then
    if let some (.pending [.inspect]) := last.ledger.lookup 0 then return "pending"
  return "inconclusive"

private def src_caught := "try{Promise.all(false).then(function(){$DONE(\"wrong\");},function(error){assert(error instanceof TypeError);}).then($DONE,$DONE);}catch(error){$DONE(`The promise should be rejected, but threw an exception: ${error.message}`);}"
theorem caught : verdict src_caught = "passed" := by kernel_rfl

private def src_assigned := "Promise.all({[Symbol.iterator]:null}).then(function(){$DONE(\"wrong\");},function(error){assert(error instanceof TypeError);}).then($DONE,$DONE);"
theorem assigned : verdict src_assigned = "passed" := by kernel_rfl

private def src_savedIdentity := "let callCount=0; let returnCount=0; let error=new Test262Error();\nlet poisoned={done:false};\nObject.defineProperty(poisoned,'value',{get(){callCount++;throw error;}});\nlet iterNextValThrows={[Symbol.iterator](){callCount++;return {next(){callCount++;return poisoned;},return(){returnCount++;return {};}};}};\nPromise.any(iterNextValThrows).then(()=>{$DONE(\"wrong\");},(reason)=>{\nassert(error instanceof Test262Error);\nassert.sameValue(reason,error);\nassert.sameValue(callCount,3);\nassert.sameValue(returnCount,0);\n}).then($DONE,$DONE);"
theorem savedIdentity : verdict src_savedIdentity = "passed" := by kernel_rfl

private def src_suppressedValue := "var iterStepThrows={}; var poisonedDone={}; var error=new Test262Error();\nObject.defineProperty(poisonedDone,'done',{get:function(){throw error;}});\nObject.defineProperty(poisonedDone,'value',{get:function(){$DONE(\"read value\");}});\niterStepThrows[Symbol.iterator]=function(){return {next:function(){return poisonedDone;}};};\nPromise.race(iterStepThrows).then(function(){$DONE(\"wrong\");},function(reason){assert.sameValue(reason,error);}).then($DONE,$DONE);"
theorem suppressedValue : verdict src_suppressedValue = "passed" := by kernel_rfl

private def src_counted := "let callCount=0; Promise.any({[Symbol.iterator](){callCount++;return false;}}).then(()=>{$DONE(\"wrong\");},(error)=>{assert.sameValue(callCount,1);assert(error instanceof TypeError);}).then($DONE,$DONE);"
theorem counted : verdict src_counted = "passed" := by kernel_rfl

private def src_surrogatePair := "Promise.any('😀x').then(v=>{assert.sameValue(v,'😀');assert.sameValue(v.length,2);},()=>{$DONE(\"wrong\");}).then($DONE,$DONE);"
theorem surrogatePair : verdict src_surrogatePair = "passed" := by kernel_rfl

private def src_isolatedHigh := "Promise.race('\\uD83Dx').then(v=>{assert.sameValue(v,'\\uD83D');assert.sameValue(v.length,1);},()=>{$DONE(\"wrong\");}).then($DONE,$DONE);"
theorem isolatedHigh : verdict src_isolatedHigh = "passed" := by kernel_rfl

private def src_aggregate := "Promise.any([]).then(()=>$DONE(\"wrong\"),error=>{assert.sameValue(Object.getPrototypeOf(error),AggregateError.prototype);assert(error instanceof AggregateError);assert.sameValue(error.errors.length,0);}).then($DONE,$DONE);"
theorem aggregate : verdict src_aggregate = "passed" := by kernel_rfl

private def src_allLength := "Promise.all('😀x').then(v=>{assert.sameValue(v.length,2);},()=>{$DONE(\"wrong\");}).then($DONE,$DONE);"
theorem allLength : verdict src_allLength = "passed" := by kernel_rfl

private def src_settledLength := "Promise.allSettled('\\uD800xy').then(v=>{assert.sameValue(v.length,3);},()=>{$DONE(\"wrong\");}).then($DONE,$DONE);"
theorem settledLength : verdict src_settledLength = "passed" := by kernel_rfl

private def src_pendingArray := "Promise.race([]).then(function(){$DONE(\"wrong\");},function(error){assert(error instanceof TypeError);}).then($DONE,$DONE);"
theorem pendingArray : verdict src_pendingArray = "pending" := by kernel_rfl

private def src_pendingText := "Promise.race('').then(function(){$DONE(\"wrong\");},function(error){assert(error instanceof TypeError);}).then($DONE,$DONE);"
theorem pendingText : verdict src_pendingText = "pending" := by kernel_rfl

private def src_doubleFailure := "Promise.all('').then(function(){$DONE(\"wrong\");},function(error){assert(error instanceof TypeError);}).then($DONE,$DONE);"
theorem doubleFailure : verdict src_doubleFailure = "double" := by kernel_rfl

private def src_doubleRejection := "Promise.any(undefined).then(v=>{assert.sameValue(v,'a');},()=>{$DONE(\"wrong\");}).then($DONE,$DONE);"
theorem doubleRejection : verdict src_doubleRejection = "double" := by kernel_rfl

private def src_notATypeError := "Promise.all(false).then(function(){$DONE(\"wrong\");},function(error){assert(error instanceof AggregateError);}).then($DONE,$DONE);"
theorem notATypeError : verdict src_notATypeError = "failed" := by kernel_rfl

private def src_notAggregate := "Promise.any([]).then(()=>$DONE(\"wrong\"),error=>{assert.sameValue(Object.getPrototypeOf(error),AggregateError.prototype);assert(error instanceof AggregateError);assert.sameValue(error.errors.length,1);}).then($DONE,$DONE);"
theorem notAggregate : verdict src_notAggregate = "failed" := by kernel_rfl

private def src_wrongCount := "let callCount=0; Promise.any({[Symbol.iterator](){callCount++;return false;}}).then(()=>{$DONE(\"wrong\");},(error)=>{assert.sameValue(callCount,0);assert(error instanceof TypeError);}).then($DONE,$DONE);"
theorem wrongCount : verdict src_wrongCount = "failed" := by kernel_rfl

private def src_unclosed := "let callCount=0; let returnCount=0; let error=new Test262Error();\nlet poisoned={done:false};\nObject.defineProperty(poisoned,'value',{get(){callCount++;throw error;}});\nlet iterNextValThrows={[Symbol.iterator](){callCount++;return {next(){callCount++;return poisoned;},return(){returnCount++;return {};}};}};\nPromise.any(iterNextValThrows).then(()=>{$DONE(\"wrong\");},(reason)=>{\nassert(error instanceof Test262Error);\nassert.sameValue(reason,error);\nassert.sameValue(callCount,3);\nassert.sameValue(returnCount,1);\n}).then($DONE,$DONE);"
theorem unclosed : verdict src_unclosed = "failed" := by kernel_rfl

private def src_rollback := "let callCount=0; let returnCount=0; let error=new Test262Error();\nlet poisoned={done:false};\nObject.defineProperty(poisoned,'value',{get(){callCount++;throw error;}});\nlet iterNextValThrows={[Symbol.iterator](){callCount++;return {next(){callCount++;return poisoned;},return(){returnCount++;return {};}};}};\nPromise.any(iterNextValThrows).then(()=>{$DONE(\"wrong\");},(reason)=>{\nassert(error instanceof Test262Error);\nassert.sameValue(reason,error);\nassert.sameValue(callCount,2);\nassert.sameValue(returnCount,0);\n}).then($DONE,$DONE);"
theorem rollback : verdict src_rollback = "failed" := by kernel_rfl

private def src_lateItem := "Promise.race('abc').then(v=>{assert.sameValue(v,'b');},()=>{$DONE(\"wrong\");}).then($DONE,$DONE);"
theorem lateItem : verdict src_lateItem = "failed" := by kernel_rfl

private def src_arrowBreak := "Promise.any([]).then(()=>$DONE(\"wrong\"),error /*\n*/ =>{assert.sameValue(Object.getPrototypeOf(error),AggregateError.prototype);assert(error instanceof AggregateError);assert.sameValue(error.errors.length,0);}).then($DONE,$DONE);"
theorem arrowBreak : verdict src_arrowBreak = "unsupported" := by kernel_rfl

private def src_returnBreak := "let callCount=0; Promise.any({[Symbol.iterator](){callCount++;return /*\n*/ false;}}).then(()=>{$DONE(\"wrong\");},(error)=>{assert.sameValue(callCount,1);assert(error instanceof TypeError);}).then($DONE,$DONE);"
theorem returnBreak : verdict src_returnBreak = "unsupported" := by kernel_rfl

private def src_throwBreak := "let callCount=0; let returnCount=0; let error=new Test262Error();\nlet poisoned={done:false};\nObject.defineProperty(poisoned,'value',{get(){callCount++;throw /*\n*/ error;}});\nlet iterNextValThrows={[Symbol.iterator](){callCount++;return {next(){callCount++;return poisoned;},return(){returnCount++;return {};}};}};\nPromise.any(iterNextValThrows).then(()=>{$DONE(\"wrong\");},(reason)=>{\nassert(error instanceof Test262Error);\nassert.sameValue(reason,error);\nassert.sameValue(callCount,3);\nassert.sameValue(returnCount,0);\n}).then($DONE,$DONE);"
theorem throwBreak : verdict src_throwBreak = "unsupported" := by kernel_rfl

private def src_postfixBreak := "let callCount=0; Promise.any({[Symbol.iterator](){callCount\n++;return false;}}).then(()=>{$DONE(\"wrong\");},(error)=>{assert.sameValue(callCount,1);assert(error instanceof TypeError);}).then($DONE,$DONE);"
theorem postfixBreak : verdict src_postfixBreak = "unsupported" := by kernel_rfl

private def src_shadowError := "let callCount=0; let returnCount=0; let error=new Test262Error();\nlet poisoned={done:false};\nObject.defineProperty(poisoned,'value',{get(){callCount++;throw error;}});\nlet iterNextValThrows={[Symbol.iterator](){callCount++;return {next(){callCount++;return poisoned;},return(){returnCount++;return {};}};}};\nPromise.any(iterNextValThrows).then(()=>{$DONE(\"wrong\");},(error)=>{\nassert(error instanceof Test262Error);\nassert.sameValue(error,error);\nassert.sameValue(callCount,3);\nassert.sameValue(returnCount,0);\n}).then($DONE,$DONE);"
theorem shadowError : verdict src_shadowError = "unsupported" := by kernel_rfl

private def src_missingSaved := "Promise.all(false).then(function(){$DONE(\"wrong\");},function(err){assert.sameValue(err,error);}).then($DONE,$DONE);"
theorem missingSaved : verdict src_missingSaved = "unsupported" := by kernel_rfl

private def src_undeclaredCounter := "Promise.any({[Symbol.iterator](){callCount++;return false;}}).then(()=>{$DONE(\"wrong\");},(error)=>{assert.sameValue(callCount,1);assert(error instanceof TypeError);}).then($DONE,$DONE);"
theorem undeclaredCounter : verdict src_undeclaredCounter = "unsupported" := by kernel_rfl

private def src_wrongReturnScope := "let callCount=0; let error=new Test262Error();\nlet poisoned={done:false};\nObject.defineProperty(poisoned,'value',{get(){callCount++;throw error;}});\nlet iterNextValThrows={[Symbol.iterator](){callCount++;return {next(){callCount++;return poisoned;},return(){returnCount++;return {};}};}};\nPromise.any(iterNextValThrows).then(()=>{$DONE(\"wrong\");},(reason)=>{\nassert(error instanceof Test262Error);\nassert.sameValue(reason,error);\nassert.sameValue(callCount,3);\nassert.sameValue(returnCount,0);\n}).then($DONE,$DONE);"
theorem wrongReturnScope : verdict src_wrongReturnScope = "unsupported" := by kernel_rfl

private def src_foreignTemplate := "try{Promise.all(false).then(function(){$DONE(\"wrong\");},function(error){assert(error instanceof TypeError);}).then($DONE,$DONE);}catch(error){$DONE(`The promise should be rejected, but threw an exception: ${other.message}`);}"
theorem foreignTemplate : verdict src_foreignTemplate = "unsupported" := by kernel_rfl

private def src_templateExecution := "try{Promise.all(false).then(function(){$DONE(\"wrong\");},function(error){assert(error instanceof TypeError);}).then($DONE,$DONE);}catch(error){$DONE(`The promise should be rejected, but threw an exception: ${$DONE()}`);}"
theorem templateExecution : verdict src_templateExecution = "unsupported" := by kernel_rfl

private def src_handlerSubstitution := "Promise.all(false).then(function(){$DONE(\"wrong\");},function(error){assert(error instanceof TypeError);}).then($DONE,assert);"
theorem handlerSubstitution : verdict src_handlerSubstitution = "unsupported" := by kernel_rfl

private def src_handlerShadowing := "Promise.all(false).then(function(){$DONE(\"wrong\");},function($DONE){assert(error instanceof TypeError);}).then($DONE,$DONE);"
theorem handlerShadowing : verdict src_handlerShadowing = "unsupported" := by kernel_rfl

private def src_unobserved := "Promise.all(false).then(function(){$DONE(\"wrong\");},function(error){}).then($DONE,$DONE);"
theorem unobserved : verdict src_unobserved = "unsupported" := by kernel_rfl

private def src_fakeCombinator := "Promise.join(false).then(function(){$DONE(\"wrong\");},function(error){assert(error instanceof TypeError);}).then($DONE,$DONE);"
theorem fakeCombinator : verdict src_fakeCombinator = "unsupported" := by kernel_rfl

private def src_missingReaction := "Promise.all(false).then(function(){$DONE(\"wrong\");},function(error){assert(error instanceof TypeError);});"
theorem missingReaction : verdict src_missingReaction = "unsupported" := by kernel_rfl

private def src_extraStatement := "Promise.all(false).then(function(){$DONE(\"wrong\");},function(error){assert(error instanceof TypeError);}).then($DONE,$DONE);$DONE();"
theorem extraStatement : verdict src_extraStatement = "unsupported" := by kernel_rfl

private def src_unexpectedIdentifier := "Promise.all(notDefined).then(function(){$DONE(\"wrong\");},function(error){assert(error instanceof TypeError);}).then($DONE,$DONE);"
theorem unexpectedIdentifier : verdict src_unexpectedIdentifier = "unsupported" := by kernel_rfl

private def src_redeclared := "let callCount=0;let callCount=0; Promise.any({[Symbol.iterator](){callCount++;return false;}}).then(()=>{$DONE(\"wrong\");},(error)=>{assert.sameValue(callCount,1);assert(error instanceof TypeError);}).then($DONE,$DONE);"
theorem redeclared : verdict src_redeclared = "unsupported" := by kernel_rfl

private def src_poisonedResolve := "Promise.resolve=null;Promise.all(false).then(function(){$DONE(\"wrong\");},function(error){assert(error instanceof TypeError);}).then($DONE,$DONE);"
theorem poisonedResolve : verdict src_poisonedResolve = "unsupported" := by kernel_rfl

private def src_dangerousValue := "var iterStepThrows={}; var poisonedDone={}; var error=new Test262Error();\nObject.defineProperty(poisonedDone,'done',{get:function(){throw error;}});\nObject.defineProperty(poisonedDone,'value',{get:function(){throw other;}});\niterStepThrows[Symbol.iterator]=function(){return {next:function(){return poisonedDone;}};};\nPromise.race(iterStepThrows).then(function(){$DONE(\"wrong\");},function(reason){assert.sameValue(reason,error);}).then($DONE,$DONE);"
theorem dangerousValue : verdict src_dangerousValue = "unsupported" := by kernel_rfl

private def src_wrongTarget := "let callCount=0; let returnCount=0; let error=new Test262Error();\nlet poisoned={done:false};\nObject.defineProperty(poisoned,'value',{get(){callCount++;throw error;}});\nlet iterNextValThrows={[Symbol.iterator](){callCount++;return {next(){callCount++;return another;},return(){returnCount++;return {};}};}};\nPromise.any(iterNextValThrows).then(()=>{$DONE(\"wrong\");},(reason)=>{\nassert(error instanceof Test262Error);\nassert.sameValue(reason,error);\nassert.sameValue(callCount,3);\nassert.sameValue(returnCount,0);\n}).then($DONE,$DONE);"
theorem wrongTarget : verdict src_wrongTarget = "unsupported" := by kernel_rfl

theorem badDoneCannotReport (trap : Guarded) :
    (stepValue (Next.badDone trap).advance).effects = [.doneGet] := rfl

theorem valueAlreadyCounted :
    (stepValue (Next.badValue true).advance).effects = [.doneGet,.valueGet,.increment] := rfl

theorem closeAfterGoodRead :
    close true (stepValue (.ok ⟨.ok false,.value .null⟩)).finished =
      [.returnGet,.close,.returned] := rfl

theorem freshDistinct :
    Test.inspect [] [] (.rejected Failure.fresh.value) .identity = some false := rfl

end JsProof.Test262.AsyncPromiseIter.Tests

#print axioms JsProof.Test262.AsyncPromiseIter.Op
#print axioms JsProof.Test262.AsyncPromiseIter.Scalar
#print axioms JsProof.Test262.AsyncPromiseIter.Failure
#print axioms JsProof.Test262.AsyncPromiseIter.Guarded
#print axioms JsProof.Test262.AsyncPromiseIter.Next
#print axioms JsProof.Test262.AsyncPromiseIter.Custom
#print axioms JsProof.Test262.AsyncPromiseIter.Subject
#print axioms JsProof.Test262.AsyncPromiseIter.ClassName
#print axioms JsProof.Test262.AsyncPromiseIter.Test
#print axioms JsProof.Test262.AsyncPromiseIter.Listener
#print axioms JsProof.Test262.AsyncPromiseIter.File
#print axioms JsProof.Test262.AsyncPromiseIter.bindSome
#print axioms JsProof.Test262.AsyncPromiseIter.guardSome
#print axioms JsProof.Test262.AsyncPromiseIter.Tokens
#print axioms JsProof.Test262.AsyncPromiseIter.Reader
#print axioms JsProof.Test262.AsyncPromiseIter.extra
#print axioms JsProof.Test262.AsyncPromiseIter.scan
#print axioms JsProof.Test262.AsyncPromiseIter.lexAll
#print axioms JsProof.Test262.AsyncPromiseIter.Scanned
#print axioms JsProof.Test262.AsyncPromiseIter.scan_sound
#print axioms JsProof.Test262.AsyncPromiseIter.take
#print axioms JsProof.Test262.AsyncPromiseIter.sameLine
#print axioms JsProof.Test262.AsyncPromiseIter.asciiKey
#print axioms JsProof.Test262.AsyncPromiseIter.noBreak
#print axioms JsProof.Test262.AsyncPromiseIter.number
#print axioms JsProof.Test262.AsyncPromiseIter.quoted
#print axioms JsProof.Test262.AsyncPromiseIter.literal
#print axioms JsProof.Test262.AsyncPromiseIter.operation
#print axioms JsProof.Test262.AsyncPromiseIter.iteratorKey
#print axioms JsProof.Test262.AsyncPromiseIter.errorValue
#print axioms JsProof.Test262.AsyncPromiseIter.Event
#print axioms JsProof.Test262.AsyncPromiseIter.Trace
#print axioms JsProof.Test262.AsyncPromiseIter.increment
#print axioms JsProof.Test262.AsyncPromiseIter.points
#print axioms JsProof.Test262.AsyncPromiseIter.points_join
#print axioms JsProof.Test262.AsyncPromiseIter.points_pair
#print axioms JsProof.Test262.AsyncPromiseIter.points_unit
#print axioms JsProof.Test262.AsyncPromiseIter.Iterator
#print axioms JsProof.Test262.AsyncPromiseIter.Called
#print axioms JsProof.Test262.AsyncPromiseIter.Method
#print axioms JsProof.Test262.AsyncPromiseIter.Subject.methodOf
#print axioms JsProof.Test262.AsyncPromiseIter.acquire
#print axioms JsProof.Test262.AsyncPromiseIter.assigned_typeError
#print axioms JsProof.Test262.AsyncPromiseIter.returned_typeError
#print axioms JsProof.Test262.AsyncPromiseIter.getter_abrupt
#print axioms JsProof.Test262.AsyncPromiseIter.text_iterator
#print axioms JsProof.Test262.AsyncPromiseIter.ValueAccess
#print axioms JsProof.Test262.AsyncPromiseIter.Guarded.field
#print axioms JsProof.Test262.AsyncPromiseIter.ResultObject
#print axioms JsProof.Test262.AsyncPromiseIter.Next.advance
#print axioms JsProof.Test262.AsyncPromiseIter.Pull
#print axioms JsProof.Test262.AsyncPromiseIter.Step
#print axioms JsProof.Test262.AsyncPromiseIter.readValue
#print axioms JsProof.Test262.AsyncPromiseIter.Step.prepend
#print axioms JsProof.Test262.AsyncPromiseIter.inspect
#print axioms JsProof.Test262.AsyncPromiseIter.stepValue
#print axioms JsProof.Test262.AsyncPromiseIter.Custom.step
#print axioms JsProof.Test262.AsyncPromiseIter.close
#print axioms JsProof.Test262.AsyncPromiseIter.done_skips_value
#print axioms JsProof.Test262.AsyncPromiseIter.exhausted_skips_value
#print axioms JsProof.Test262.AsyncPromiseIter.step_no_close
#print axioms JsProof.Test262.AsyncPromiseIter.after_value_close
#print axioms JsProof.Test262.AsyncPromiseIter.nativeEvents
#print axioms JsProof.Test262.AsyncPromiseIter.Attempt
#print axioms JsProof.Test262.AsyncPromiseIter.prepare
#print axioms JsProof.Test262.AsyncPromiseIter.acquisition_abrupt
#print axioms JsProof.Test262.AsyncPromiseIter.custom_abrupt
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.Setup
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.counters
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.counted
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.savedError
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.thrown
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.throwSaved
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.returnStmt
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.procedure
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.property
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.endProperty
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.guarded
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.badDone
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.badValue
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.finishMethod
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.setupMethod
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.iteratorGetter
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.emptyObject
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.poisonedValue
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.preamble
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.subject
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.Scope
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.argName
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.parameters
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.arrowHead
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.className
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.callbackArg
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.instanceTest
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.sameTest
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.assertion
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.tailTests
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.complain
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.block
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.listener
#print axioms JsProof.Test262.AsyncPromiseIter.Decode.catchHandler
#print axioms JsProof.Test262.AsyncPromiseIter.parse
#print axioms JsProof.Test262.AsyncPromiseIter.Failure.value
#print axioms JsProof.Test262.AsyncPromiseIter.Failure.className
#print axioms JsProof.Test262.AsyncPromiseIter.undef
#print axioms JsProof.Test262.AsyncPromiseIter.arrayResult
#print axioms JsProof.Test262.AsyncPromiseIter.assertionFailure
#print axioms JsProof.Test262.AsyncPromiseIter.failure
#print axioms JsProof.Test262.AsyncPromiseIter.failure_roundtrip
#print axioms JsProof.Test262.AsyncPromiseIter.reason_injective
#print axioms JsProof.Test262.AsyncPromiseIter.Work
#print axioms JsProof.Test262.AsyncPromiseIter.Ledger
#print axioms JsProof.Test262.AsyncPromiseIter.reserved
#print axioms JsProof.Test262.AsyncPromiseIter.send
#print axioms JsProof.Test262.AsyncPromiseIter.sendAll
#print axioms JsProof.Test262.AsyncPromiseIter.prepareAggregate
#print axioms JsProof.Test262.AsyncPromiseIter.listen
#print axioms JsProof.Test262.AsyncPromiseIter.Verdict
#print axioms JsProof.Test262.AsyncPromiseIter.Batch
#print axioms JsProof.Test262.AsyncPromiseIter.launch
#print axioms JsProof.Test262.AsyncPromiseIter.Synchronous
#print axioms JsProof.Test262.AsyncPromiseIter.invoke
#print axioms JsProof.Test262.AsyncPromiseIter.continueCall
#print axioms JsProof.Test262.AsyncPromiseIter.File.start
#print axioms JsProof.Test262.AsyncPromiseIter.catch_synchronous
#print axioms JsProof.Test262.AsyncPromiseIter.File.start_eq
#print axioms JsProof.Test262.AsyncPromiseIter.File.returned
#print axioms JsProof.Test262.AsyncPromiseIter.countEvent
#print axioms JsProof.Test262.AsyncPromiseIter.Test.inspect
#print axioms JsProof.Test262.AsyncPromiseIter.identity_iff
#print axioms JsProof.Test262.AsyncPromiseIter.verify
#print axioms JsProof.Test262.AsyncPromiseIter.Listener.evaluate
#print axioms JsProof.Test262.AsyncPromiseIter.File.callback
#print axioms JsProof.Test262.AsyncPromiseIter.verify_iff
#print axioms JsProof.Test262.AsyncPromiseIter.listener_iff
#print axioms JsProof.Test262.AsyncPromiseIter.Acquired
#print axioms JsProof.Test262.AsyncPromiseIter.acquire_iff
#print axioms JsProof.Test262.AsyncPromiseIter.Prepared
#print axioms JsProof.Test262.AsyncPromiseIter.prepare_iff
#print axioms JsProof.Test262.AsyncPromiseIter.Prepared.unique
#print axioms JsProof.Test262.AsyncPromiseIter.Counters
#print axioms JsProof.Test262.AsyncPromiseIter.Counters.apply
#print axioms JsProof.Test262.AsyncPromiseIter.count_append
#print axioms JsProof.Test262.AsyncPromiseIter.Counters.append
#print axioms JsProof.Test262.AsyncPromiseIter.Custom.writes
#print axioms JsProof.Test262.AsyncPromiseIter.custom_effects
#print axioms JsProof.Test262.AsyncPromiseIter.element
#print axioms JsProof.Test262.AsyncPromiseIter.later_ignored
#print axioms JsProof.Test262.AsyncPromiseIter.Batch.put
#print axioms JsProof.Test262.AsyncPromiseIter.Verdict.result
#print axioms JsProof.Test262.AsyncPromiseIter.Verdict.signals
#print axioms JsProof.Test262.AsyncPromiseIter.Batch.check
#print axioms JsProof.Test262.AsyncPromiseIter.Batch.finish
#print axioms JsProof.Test262.AsyncPromiseIter.perform
#print axioms JsProof.Test262.AsyncPromiseIter.Phase
#print axioms JsProof.Test262.AsyncPromiseIter.Work.phase
#print axioms JsProof.Test262.AsyncPromiseIter.Batch.shift
#print axioms JsProof.Test262.AsyncPromiseIter.advance
#print axioms JsProof.Test262.AsyncPromiseIter.advance_fifo
#print axioms JsProof.Test262.AsyncPromiseIter.drain
#print axioms JsProof.Test262.AsyncPromiseIter.Runs
#print axioms JsProof.Test262.AsyncPromiseIter.drain_iff
#print axioms JsProof.Test262.AsyncPromiseIter.plan
#print axioms JsProof.Test262.AsyncPromiseIter.Batch.quiet
#print axioms JsProof.Test262.AsyncPromiseIter.Batch.complete
#print axioms JsProof.Test262.AsyncPromiseIter.File.run
#print axioms JsProof.Test262.AsyncPromiseIter.File.check
#print axioms JsProof.Test262.AsyncPromiseIter.File.Execution
#print axioms JsProof.Test262.AsyncPromiseIter.File.Success
#print axioms JsProof.Test262.AsyncPromiseIter.File.run_iff
#print axioms JsProof.Test262.AsyncPromiseIter.File.Execution.unique
#print axioms JsProof.Test262.AsyncPromiseIter.File.check_iff
#print axioms JsProof.Test262.AsyncPromiseIter.rejectedState
#print axioms JsProof.Test262.AsyncPromiseIter.reject_returns
#print axioms JsProof.Test262.AsyncPromiseIter.observed
#print axioms JsProof.Test262.AsyncPromiseIter.queued
#print axioms JsProof.Test262.AsyncPromiseIter.rejection_handled
#print axioms JsProof.Test262.AsyncPromiseIter.launch_rejected
#print axioms JsProof.Test262.AsyncPromiseIter.pending
#print axioms JsProof.Test262.AsyncPromiseIter.launch_empty
#print axioms JsProof.Test262.AsyncPromiseIter.empty_race
#print axioms JsProof.Test262.AsyncPromiseIter.pending_stuck
#print axioms JsProof.Test262.AsyncPromiseIter.posted
#print axioms JsProof.Test262.AsyncPromiseIter.delivered
#print axioms JsProof.Test262.AsyncPromiseIter.queued_inspect
#print axioms JsProof.Test262.AsyncPromiseIter.posted_report
#print axioms JsProof.Test262.AsyncPromiseIter.delivered_complete
#print axioms JsProof.Test262.AsyncPromiseIter.complaint_twice
#print axioms JsProof.Test262.AsyncPromiseIter.failed_assertion
#print axioms JsProof.Test262.AsyncPromiseIter.two_jobs
#print axioms JsProof.Test262.AsyncPromiseIter.immediate_iff
#print axioms JsProof.Test262.AsyncPromiseIter.rejected_iff
#print axioms JsProof.Test262.AsyncPromiseIter.Runs.append
#print axioms JsProof.Test262.AsyncPromiseIter.inspected
#print axioms JsProof.Test262.AsyncPromiseIter.reported
#print axioms JsProof.Test262.AsyncPromiseIter.item_step
#print axioms JsProof.Test262.AsyncPromiseIter.Runs.items
#print axioms JsProof.Test262.AsyncPromiseIter.Batch.complete_post
#print axioms JsProof.Test262.AsyncPromiseIter.Runs.final_jobs
#print axioms JsProof.Test262.AsyncPromiseIter.Attempt.count
#print axioms JsProof.Test262.AsyncPromiseIter.active_plan
#print axioms JsProof.Test262.AsyncPromiseIter.File.initial
#print axioms JsProof.Test262.AsyncPromiseIter.File.Success.post
#print axioms JsProof.Test262.AsyncPromiseIter.File.rejection
#print axioms JsProof.Test262.AsyncPromiseIter.File.custom_rejection
#print axioms JsProof.Test262.AsyncPromiseIter.Pass
#print axioms JsProof.Test262.AsyncPromiseIter.pass
#print axioms JsProof.Test262.AsyncPromiseIter.Pass.checked
#print axioms JsProof.Test262.AsyncPromiseIter.Pass.completed
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.caught
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.assigned
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.savedIdentity
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.suppressedValue
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.counted
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.surrogatePair
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.isolatedHigh
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.aggregate
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.allLength
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.settledLength
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.pendingArray
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.pendingText
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.doubleFailure
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.doubleRejection
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.notATypeError
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.notAggregate
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.wrongCount
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.unclosed
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.rollback
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.lateItem
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.arrowBreak
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.returnBreak
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.throwBreak
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.postfixBreak
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.shadowError
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.missingSaved
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.undeclaredCounter
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.wrongReturnScope
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.foreignTemplate
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.templateExecution
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.handlerSubstitution
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.handlerShadowing
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.unobserved
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.fakeCombinator
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.missingReaction
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.extraStatement
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.unexpectedIdentifier
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.redeclared
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.poisonedResolve
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.dangerousValue
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.wrongTarget
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.badDoneCannotReport
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.valueAlreadyCounted
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.closeAfterGoodRead
#print axioms JsProof.Test262.AsyncPromiseIter.Tests.freshDistinct
