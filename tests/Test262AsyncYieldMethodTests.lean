import Test262AsyncYieldMethod
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AsyncYieldMethod.Tests


def acceptsText (body : String) : Bool :=
  match lexAll body with
  | .ok ts =>
    match parse ts with
    | some p => check p
    | none => false
  | _ => false

def throwable (method requested gap : String) :=
  "var token={};var asyncIter={[Symbol.asyncIterator](){return this;}," ++
  "next(){return {done:false,value:undefined,};}," ++ method ++
  "(){return {done:false,get value(){throw" ++ gap ++ "token;}};}};" ++
  "async function*f(){var thrown;try{yield*asyncIter;}catch(e){thrown=e;}return thrown;}" ++
  "var iter=f();iter.next().then(()=>{iter." ++ requested ++
  "().then(({value})=>{assert.sameValue(value,token);}).then($DONE,$DONE);}).catch($DONE);"

def nullMethod (number : String) :=
  "var returnGets=0;var asyncIterable={[Symbol.asyncIterator]:function(){return this;}," ++
  "next:function(){return {value:1,done:false};},get return(){returnGets+=1;return null;},};" ++
  "async function*asyncGenerator(){yield*asyncIterable;}var asyncIterator=asyncGenerator();" ++
  "asyncIterator.next().then(function(){return asyncIterator.return(2).then(function(result){" ++
  "assert.sameValue(result.value,2);assert.sameValue(result.done,true);" ++
  "assert.sameValue(returnGets," ++ number ++ ");});}).then($DONE,$DONE);"

theorem thrownToken : acceptsText (throwable "throw" "throw" "/* x */") = true :=
  by kernel_rfl

theorem mismatch : acceptsText (throwable "return" "throw" " ") = false :=
  by kernel_rfl

theorem countOnce : acceptsText (nullMethod "1") = true := by kernel_rfl

theorem neverTwice : acceptsText (nullMethod "2") = false := by kernel_rfl


theorem newlineThrows : acceptsText (throwable "throw" "throw" "/*\n*/") = false := by kernel_rfl

theorem extraDone : acceptsText (nullMethod "1" ++ "$DONE();") = false := by kernel_rfl

theorem leaves : acceptsText (throwable "return" "return" " ") = true := by kernel_rfl

theorem positive (f : Form) :
    check ⟨f,observations f⟩ = true := check_iff.mpr ((passes_iff _).mpr rfl)

theorem promiseNotText :
    check ⟨.rawPromise,[GeneratorMeta.str "unwrapped value"]⟩ = false := by kernel_rfl

theorem rejectionCounts :
    check ⟨.nullThrow,[typeErrorConstructor,GeneratorMeta.num 1,GeneratorMeta.num 0]⟩ =
      false := by kernel_rfl

theorem recoveredOther :
    check ⟨.caught .leave,[.object 2]⟩ = false := by kernel_rfl

theorem emptyReportsNoArgument :
    ((driver ⟨.emptyArray,[]⟩).run 3).map (fun t => t.data.reports) = some [[]] := by kernel_rfl

theorem failedForwarded :
    ((driver ⟨.missingReturn,[GeneratorMeta.num 2,GeneratorMeta.flag true]⟩).run 9).map
      (fun t => (t.data.reports,t.tasks.unhandled)) = some ([[Async.Value.testError 0]],[]) :=
  by kernel_rfl

theorem threeArities :
    budget (.caught .next) = 4 ∧ budget (.caught .leave) = 8 ∧ budget (.caught .raise) = 7 :=
  ⟨rfl,rfl,rfl⟩


end JsProof.Test262.AsyncYieldMethod.Tests

#print axioms JsProof.Test262.AsyncPrefix.walk
#print axioms JsProof.Test262.AsyncPrefix.walk_run
#print axioms JsProof.Test262.AsyncPrefix.Summary
#print axioms JsProof.Test262.AsyncPrefix.trail
#print axioms JsProof.Test262.AsyncPrefix.total
#print axioms JsProof.Test262.AsyncPrefix.data_unique
#print axioms JsProof.Test262.AsyncYieldMethod.Method
#print axioms JsProof.Test262.AsyncYieldMethod.Form
#print axioms JsProof.Test262.AsyncYieldMethod.Event
#print axioms JsProof.Test262.AsyncYieldMethod.Store
#print axioms JsProof.Test262.AsyncYieldMethod.Outcome
#print axioms JsProof.Test262.AsyncYieldMethod.emit
#print axioms JsProof.Test262.AsyncYieldMethod.asyncKey
#print axioms JsProof.Test262.AsyncYieldMethod.syncKey
#print axioms JsProof.Test262.AsyncYieldMethod.token
#print axioms JsProof.Test262.AsyncYieldMethod.innerPromise
#print axioms JsProof.Test262.AsyncYieldMethod.protocolError
#print axioms JsProof.Test262.AsyncYieldMethod.typeErrorConstructor
#print axioms JsProof.Test262.AsyncYieldMethod.getter
#print axioms JsProof.Test262.AsyncYieldMethod.methods
#print axioms JsProof.Test262.AsyncYieldMethod.source
#print axioms JsProof.Test262.AsyncYieldMethod.record
#print axioms JsProof.Test262.AsyncYieldMethod.firstRecord
#print axioms JsProof.Test262.AsyncYieldMethod.realm
#print axioms JsProof.Test262.AsyncYieldMethod.call
#print axioms JsProof.Test262.AsyncYieldMethod.read
#print axioms JsProof.Test262.AsyncYieldMethod.normal
#print axioms JsProof.Test262.AsyncYieldMethod.getMethod
#print axioms JsProof.Test262.AsyncYieldMethod.invoke
#print axioms JsProof.Test262.AsyncYieldMethod.initial
#print axioms JsProof.Test262.AsyncYieldMethod.inspect
#print axioms JsProof.Test262.AsyncYieldMethod.constructor
#print axioms JsProof.Test262.AsyncYieldMethod.first_method
#print axioms JsProof.Test262.AsyncYieldMethod.throwing_read
#print axioms JsProof.Test262.AsyncYieldMethod.no_unwrap
#print axioms JsProof.Test262.AsyncYieldMethod.error_constructor
#print axioms JsProof.Test262.AsyncYieldMethod.intrinsics
#print axioms JsProof.Test262.AsyncYieldMethod.locate
#print axioms JsProof.Test262.AsyncYieldMethod.poison
#print axioms JsProof.Test262.AsyncYieldMethod.install
#print axioms JsProof.Test262.AsyncYieldMethod.polluted
#print axioms JsProof.Test262.AsyncYieldMethod.installed
#print axioms JsProof.Test262.AsyncYieldMethod.poisoned
#print axioms JsProof.Test262.AsyncYieldMethod.emptyStep
#print axioms JsProof.Test262.AsyncYieldMethod.acquire
#print axioms JsProof.Test262.AsyncYieldMethod.unobserved
#print axioms JsProof.Test262.AsyncYieldMethod.one_wrap
#print axioms JsProof.Test262.AsyncYieldMethod.Transfer
#print axioms JsProof.Test262.AsyncYieldMethod.Transition
#print axioms JsProof.Test262.AsyncYieldMethod.start
#print axioms JsProof.Test262.AsyncYieldMethod.close
#print axioms JsProof.Test262.AsyncYieldMethod.issue
#print axioms JsProof.Test262.AsyncYieldMethod.afterRecord
#print axioms JsProof.Test262.AsyncYieldMethod.firstEvents
#print axioms JsProof.Test262.AsyncYieldMethod.abrupt_caught
#print axioms JsProof.Test262.AsyncYieldMethod.first_caught
#print axioms JsProof.Test262.AsyncYieldMethod.null_return
#print axioms JsProof.Test262.AsyncYieldMethod.absent_return
#print axioms JsProof.Test262.AsyncYieldMethod.null_throw
#print axioms JsProof.Test262.AsyncYieldMethod.fresh_method
#print axioms JsProof.Test262.AsyncYieldMethod.promise_payload
#print axioms JsProof.Test262.AsyncYieldMethod.Program
#print axioms JsProof.Test262.AsyncYieldMethod.Task
#print axioms JsProof.Test262.AsyncYieldMethod.Reply
#print axioms JsProof.Test262.AsyncYieldMethod.State
#print axioms JsProof.Test262.AsyncYieldMethod.Job
#print axioms JsProof.Test262.AsyncYieldMethod.Ops
#print axioms JsProof.Test262.AsyncYieldMethod.Batch
#print axioms JsProof.Test262.AsyncYieldMethod.Driver
#print axioms JsProof.Test262.AsyncYieldMethod.World
#print axioms JsProof.Test262.AsyncYieldMethod.undef
#print axioms JsProof.Test262.AsyncYieldMethod.unit
#print axioms JsProof.Test262.AsyncYieldMethod.native
#print axioms JsProof.Test262.AsyncYieldMethod.packet
#print axioms JsProof.Test262.AsyncYieldMethod.nextSlot
#print axioms JsProof.Test262.AsyncYieldMethod.awaitValue
#print axioms JsProof.Test262.AsyncYieldMethod.adopt
#print axioms JsProof.Test262.AsyncYieldMethod.resolve
#print axioms JsProof.Test262.AsyncYieldMethod.reject
#print axioms JsProof.Test262.AsyncYieldMethod.ordinaryAwait
#print axioms JsProof.Test262.AsyncYieldMethod.transfer
#print axioms JsProof.Test262.AsyncYieldMethod.resumeRecord
#print axioms JsProof.Test262.AsyncYieldMethod.argument
#print axioms JsProof.Test262.AsyncYieldMethod.resumeReturn
#print axioms JsProof.Test262.AsyncYieldMethod.finishReturn
#print axioms JsProof.Test262.AsyncYieldMethod.preserve_token
#print axioms JsProof.Test262.AsyncYieldMethod.raw_payload
#print axioms JsProof.Test262.AsyncYieldMethod.reserve
#print axioms JsProof.Test262.AsyncYieldMethod.attach
#print axioms JsProof.Test262.AsyncYieldMethod.runArray
#print axioms JsProof.Test262.AsyncYieldMethod.launch
#print axioms JsProof.Test262.AsyncYieldMethod.caughtLater
#print axioms JsProof.Test262.AsyncYieldMethod.inputOps
#print axioms JsProof.Test262.AsyncYieldMethod.returned
#print axioms JsProof.Test262.AsyncYieldMethod.rejected
#print axioms JsProof.Test262.AsyncYieldMethod.enter
#print axioms JsProof.Test262.AsyncYieldMethod.relay
#print axioms JsProof.Test262.AsyncYieldMethod.forward
#print axioms JsProof.Test262.AsyncYieldMethod.reject_then_adopt
#print axioms JsProof.Test262.AsyncYieldMethod.gets
#print axioms JsProof.Test262.AsyncYieldMethod.one
#print axioms JsProof.Test262.AsyncYieldMethod.two
#print axioms JsProof.Test262.AsyncYieldMethod.seen
#print axioms JsProof.Test262.AsyncYieldMethod.observe
#print axioms JsProof.Test262.AsyncYieldMethod.report
#print axioms JsProof.Test262.AsyncYieldMethod.dispatch
#print axioms JsProof.Test262.AsyncYieldMethod.handle
#print axioms JsProof.Test262.AsyncYieldMethod.accepts
#print axioms JsProof.Test262.AsyncYieldMethod.driver
#print axioms JsProof.Test262.AsyncYieldMethod.Executed
#print axioms JsProof.Test262.AsyncYieldMethod.beforePath
#print axioms JsProof.Test262.AsyncYieldMethod.following
#print axioms JsProof.Test262.AsyncYieldMethod.checkSlot
#print axioms JsProof.Test262.AsyncYieldMethod.checkOutcome
#print axioms JsProof.Test262.AsyncYieldMethod.checkpointJob
#print axioms JsProof.Test262.AsyncYieldMethod.history
#print axioms JsProof.Test262.AsyncYieldMethod.budget
#print axioms JsProof.Test262.AsyncYieldMethod.trace
#print axioms JsProof.Test262.AsyncYieldMethod.results
#print axioms JsProof.Test262.AsyncYieldMethod.observations
#print axioms JsProof.Test262.AsyncYieldMethod.finalHeap
#print axioms JsProof.Test262.AsyncYieldMethod.beforeState
#print axioms JsProof.Test262.AsyncYieldMethod.checkpoint
#print axioms JsProof.Test262.AsyncYieldMethod.arrive
#print axioms JsProof.Test262.AsyncYieldMethod.independent
#print axioms JsProof.Test262.AsyncYieldMethod.beforeCheck
#print axioms JsProof.Test262.AsyncYieldMethod.identity
#print axioms JsProof.Test262.AsyncYieldMethod.unhandled_temporarily
#print axioms JsProof.Test262.AsyncYieldMethod.decision
#print axioms JsProof.Test262.AsyncYieldMethod.observed
#print axioms JsProof.Test262.AsyncYieldMethod.after
#print axioms JsProof.Test262.AsyncYieldMethod.observation
#print axioms JsProof.Test262.AsyncYieldMethod.next_job
#print axioms JsProof.Test262.AsyncYieldMethod.suffixRun
#print axioms JsProof.Test262.AsyncYieldMethod.run_exact
#print axioms JsProof.Test262.AsyncYieldMethod.finalData
#print axioms JsProof.Test262.AsyncYieldMethod.outcome
#print axioms JsProof.Test262.AsyncYieldMethod.good
#print axioms JsProof.Test262.AsyncYieldMethod.bad
#print axioms JsProof.Test262.AsyncYieldMethod.summary
#print axioms JsProof.Test262.AsyncYieldMethod.starts_empty
#print axioms JsProof.Test262.AsyncYieldMethod.step_event
#print axioms JsProof.Test262.AsyncYieldMethod.cost
#print axioms JsProof.Test262.AsyncYieldMethod.total
#print axioms JsProof.Test262.AsyncYieldMethod.accepted_iff
#print axioms JsProof.Test262.AsyncYieldMethod.passes_iff
#print axioms JsProof.Test262.AsyncYieldMethod.check
#print axioms JsProof.Test262.AsyncYieldMethod.check_iff
#print axioms JsProof.Test262.AsyncYieldMethod.execution
#print axioms JsProof.Test262.AsyncYieldMethod.Tokens
#print axioms JsProof.Test262.AsyncYieldMethod.lexAll
#print axioms JsProof.Test262.AsyncYieldMethod.same
#print axioms JsProof.Test262.AsyncYieldMethod.endCall
#print axioms JsProof.Test262.AsyncYieldMethod.thenCall
#print axioms JsProof.Test262.AsyncYieldMethod.doneCall
#print axioms JsProof.Test262.AsyncYieldMethod.arrow
#print axioms JsProof.Test262.AsyncYieldMethod.generator
#print axioms JsProof.Test262.AsyncYieldMethod.delegate
#print axioms JsProof.Test262.AsyncYieldMethod.directStart
#print axioms JsProof.Test262.AsyncYieldMethod.throwingValue
#print axioms JsProof.Test262.AsyncYieldMethod.abrupt
#print axioms JsProof.Test262.AsyncYieldMethod.sourceObject
#print axioms JsProof.Test262.AsyncYieldMethod.tokenObserver
#print axioms JsProof.Test262.AsyncYieldMethod.tokenTail
#print axioms JsProof.Test262.AsyncYieldMethod.tokenClient
#print axioms JsProof.Test262.AsyncYieldMethod.poisonedMethod
#print axioms JsProof.Test262.AsyncYieldMethod.rawClient
#print axioms JsProof.Test262.AsyncYieldMethod.getterBody
#print axioms JsProof.Test262.AsyncYieldMethod.arrayClient
#print axioms JsProof.Test262.AsyncYieldMethod.counter
#print axioms JsProof.Test262.AsyncYieldMethod.countGetter
#print axioms JsProof.Test262.AsyncYieldMethod.setup
#print axioms JsProof.Test262.AsyncYieldMethod.numTest
#print axioms JsProof.Test262.AsyncYieldMethod.rejectTail
#print axioms JsProof.Test262.AsyncYieldMethod.promiseArg
#print axioms JsProof.Test262.AsyncYieldMethod.resolveTail
#print axioms JsProof.Test262.AsyncYieldMethod.methodClient
#print axioms JsProof.Test262.AsyncYieldMethod.parse
#print axioms JsProof.Test262.AsyncYieldMethod.Pass
#print axioms JsProof.Test262.AsyncYieldMethod.pass
#print axioms JsProof.Test262.AsyncYieldMethod.Pass.replay
#print axioms JsProof.Test262.AsyncYieldMethod.Pass.fifo
#print axioms JsProof.Test262.AsyncYieldMethod.observations_iff
#print axioms JsProof.Test262.AsyncYieldMethod.Tests.thrownToken
#print axioms JsProof.Test262.AsyncYieldMethod.Tests.mismatch
#print axioms JsProof.Test262.AsyncYieldMethod.Tests.countOnce
#print axioms JsProof.Test262.AsyncYieldMethod.Tests.neverTwice
#print axioms JsProof.Test262.AsyncYieldMethod.Tests.newlineThrows
#print axioms JsProof.Test262.AsyncYieldMethod.Tests.extraDone
#print axioms JsProof.Test262.AsyncYieldMethod.Tests.leaves
#print axioms JsProof.Test262.AsyncYieldMethod.Tests.positive
#print axioms JsProof.Test262.AsyncYieldMethod.Tests.promiseNotText
#print axioms JsProof.Test262.AsyncYieldMethod.Tests.rejectionCounts
#print axioms JsProof.Test262.AsyncYieldMethod.Tests.recoveredOther
#print axioms JsProof.Test262.AsyncYieldMethod.Tests.emptyReportsNoArgument
#print axioms JsProof.Test262.AsyncYieldMethod.Tests.failedForwarded
#print axioms JsProof.Test262.AsyncYieldMethod.Tests.threeArities
