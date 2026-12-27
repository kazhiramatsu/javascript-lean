import Test262AsyncFromSync
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AsyncFromSync.Tests

private def read (s : String) : Option Program := do
  let .ok tokens := lexAll s | none
  parse tokens


private def accepts (mode : Bool) (s : String) := (read s).any (checkFor mode)

private def startObject := "var obj={[Symbol.iterator](){return {next(){return {value:5,done:false}},"
private def normalReturn := "return(){return {value:Promise.resolve(9),done:true}}"
private def atObject := "}}};async function* asyncg(){yield* obj}let iter=asyncg();"
private def outer := "iter.next().then(function(result){"
private def enter := "iter.return().then(function(result){"
private def valueTest := "assert.sameValue(result.value,9);"
private def terminal := "iter.next().then(({done,value})=>{assert.sameValue(done,true);" ++
  "assert.sameValue(value,undefined)}).then($DONE,$DONE);"
private def leave := "}).catch($DONE);}).catch($DONE);"
private def probe (operation test : String) (last : String := terminal) :=
  startObject ++ operation ++ atObject ++ outer ++ enter ++ test ++ last ++ leave
private def nested := probe normalReturn valueTest

example : accepts true nested = true := by kernel_rfl

private def rejected := "var thrownError=new Error('sentinel');" ++ startObject ++
  "get return(){throw thrownError}}" ++ "}};async function* asyncg(){yield* obj}" ++
  "let iter=asyncg();" ++ outer ++ enter ++
  "throw new Test262Error('unexpected')},function(err){" ++
  "assert.sameValue(err,thrownError);" ++ terminal ++ leave
private def sync := "function* g(){}async function* asyncg(){yield* g()}" ++
  "var result=asyncg().next();assert(result instanceof Promise,'identity')"

example : accepts true rejected = true := by kernel_rfl
example : accepts false sync = true := by kernel_rfl

private def within (s : String) (n : Nat) := (read s).any (fun p => p.checkWithin n)

example : within nested 11 = true := by kernel_rfl
example : within nested 10 = false := by kernel_rfl
example : within rejected 10 = true := by kernel_rfl
example : within rejected 9 = false := by kernel_rfl
example : within sync 2 = true := by kernel_rfl
example : within sync 1 = false := by kernel_rfl

example : accepts false nested = false := by kernel_rfl
example : accepts true sync = false := by kernel_rfl
example : (read (nested ++ "x();")).isSome = false := by kernel_rfl
example : (read (probe normalReturn valueTest "")).isSome = false := by kernel_rfl
example : (read (probe "return(){throw undeclared}" valueTest)).isSome = false := by kernel_rfl
example : (read (probe "return(){return/*\n*/{value:9,done:true}}" valueTest)).isSome = false :=
  by kernel_rfl
example : (read (probe normalReturn "assert.sameValue(result.value,9,side());")).isSome = false :=
  by kernel_rfl
example : (read (probe normalReturn "assert.sameValue(result.value,9);$DONE();")).isSome = false :=
  by kernel_rfl
example : (read ("let Promise={};" ++ sync)).isSome = false := by kernel_rfl
example : (read (probe normalReturn "assert.sameValue(result.value,val);")).isSome = false :=
  by kernel_rfl
example : (read (probe normalReturn valueTest
    "iter.next().then(({done,value})/*\n*/=>{assert.sameValue(done,true);assert.sameValue(value,undefined)}).then($DONE,$DONE);")).isSome =
    false := by kernel_rfl

private def wrong := probe normalReturn "assert.sameValue(result.value,8);"
example : (read wrong).isSome = true := by kernel_rfl
example : accepts true wrong = false := by kernel_rfl
example : accepts true (probe "return(){return 1}" valueTest) = false := by kernel_rfl

private def unfinished : Iterator :=
  ⟨.object (.values false (.rejected .saved)),.callThrows .injected,.absent⟩

example : adapter unfinished next =
    ⟨[.call next,.readDone,.readValue,.promiseResolve (.rejected .saved),
      .pause (.wrapper (.reject .saved)),.close,.get .leave,.call ⟨.leave,none⟩],
      .reject .saved⟩ := by kernel_rfl

example : adapter unfinished ⟨.raise,some .saved⟩ =
    ⟨[.get .raise,.close,.get .leave,.call ⟨.leave,none⟩],.reject .injected⟩ := by kernel_rfl

example : adapter {unfinished with leave := .primitive} ⟨.raise,none⟩ =
    ⟨[.get .raise,.close,.get .leave,.call ⟨.leave,none⟩],.reject (.fault .closeResult)⟩ :=
  by kernel_rfl

example : adapter {unfinished with leave := .object (.values false (.rejected .saved))}
    ⟨.leave,none⟩ =
    ⟨[.get .leave,.call ⟨.leave,none⟩,.readDone,.readValue,.promiseResolve (.rejected .saved),
      .pause (.wrapper (.reject .saved))],.reject .saved⟩ := by kernel_rfl

example : adapter {unfinished with next := .object (.values false (.poisoned .saved))}
    next = ⟨[.call next,.readDone,.readValue,.promiseResolve (.poisoned .saved),
      .close,.get .leave,.call ⟨.leave,none⟩],.reject .saved⟩ := by kernel_rfl

example : adapter {unfinished with next := .object (.values true (.poisoned .saved))}
    next = ⟨[.call next,.readDone,.readValue,.promiseResolve (.poisoned .saved)],
      .reject .saved⟩ := by kernel_rfl


end JsProof.Test262.AsyncFromSync.Tests

#print axioms JsProof.Test262.AsyncFromSync.Fault
#print axioms JsProof.Test262.AsyncFromSync.Payload
#print axioms JsProof.Test262.AsyncFromSync.Result
#print axioms JsProof.Test262.AsyncFromSync.Op
#print axioms JsProof.Test262.AsyncFromSync.Op.closeOnRejection
#print axioms JsProof.Test262.AsyncFromSync.Request
#print axioms JsProof.Test262.AsyncFromSync.Request.value
#print axioms JsProof.Test262.AsyncFromSync.Wrapper
#print axioms JsProof.Test262.AsyncFromSync.Record
#print axioms JsProof.Test262.AsyncFromSync.Method
#print axioms JsProof.Test262.AsyncFromSync.Iterator
#print axioms JsProof.Test262.AsyncFromSync.Iterator.method
#print axioms JsProof.Test262.AsyncFromSync.Wait
#print axioms JsProof.Test262.AsyncFromSync.Event
#print axioms JsProof.Test262.AsyncFromSync.Step
#print axioms JsProof.Test262.AsyncFromSync.Step.prepend
#print axioms JsProof.Test262.AsyncFromSync.cleanup
#print axioms JsProof.Test262.AsyncFromSync.close
#print axioms JsProof.Test262.AsyncFromSync.onFailure
#print axioms JsProof.Test262.AsyncFromSync.unwrap
#print axioms JsProof.Test262.AsyncFromSync.continuation
#print axioms JsProof.Test262.AsyncFromSync.absent
#print axioms JsProof.Test262.AsyncFromSync.perform
#print axioms JsProof.Test262.AsyncFromSync.adapter
#print axioms JsProof.Test262.AsyncFromSync.cleanup_no_value
#print axioms JsProof.Test262.AsyncFromSync.cleanup_once
#print axioms JsProof.Test262.AsyncFromSync.close_keeps_throw
#print axioms JsProof.Test262.AsyncFromSync.missing_with_error
#print axioms JsProof.Test262.AsyncFromSync.missing_without_error
#print axioms JsProof.Test262.AsyncFromSync.next_forward
#print axioms JsProof.Test262.AsyncFromSync.return_forward
#print axioms JsProof.Test262.AsyncFromSync.return_absent
#print axioms JsProof.Test262.AsyncFromSync.throw_absent
#print axioms JsProof.Test262.AsyncFromSync.done_stops
#print axioms JsProof.Test262.AsyncFromSync.value_stops
#print axioms JsProof.Test262.AsyncFromSync.plain_unwrap
#print axioms JsProof.Test262.AsyncFromSync.rejected_queued
#print axioms JsProof.Test262.AsyncFromSync.onFailure_exact
#print axioms JsProof.Test262.AsyncFromSync.return_no_close
#print axioms JsProof.Test262.AsyncFromSync.complete_no_close
#print axioms JsProof.Test262.AsyncFromSync.unfinished_closes
#print axioms JsProof.Test262.AsyncFromSync.Phase
#print axioms JsProof.Test262.AsyncFromSync.Generator
#print axioms JsProof.Test262.AsyncFromSync.Generator.iterator
#print axioms JsProof.Test262.AsyncFromSync.Request.forward
#print axioms JsProof.Test262.AsyncFromSync.advanceBody
#print axioms JsProof.Test262.AsyncFromSync.delegate
#print axioms JsProof.Test262.AsyncFromSync.terminal
#print axioms JsProof.Test262.AsyncFromSync.advance
#print axioms JsProof.Test262.AsyncFromSync.Result.phase
#print axioms JsProof.Test262.AsyncFromSync.delegated_request
#print axioms JsProof.Test262.AsyncFromSync.rejected
#print axioms JsProof.Test262.AsyncFromSync.yielded
#print axioms JsProof.Test262.AsyncFromSync.return_precedes
#print axioms JsProof.Test262.AsyncFromSync.delegated_done
#print axioms JsProof.Test262.AsyncFromSync.final_next
#print axioms JsProof.Test262.AsyncFromSync.terminal_stable
#print axioms JsProof.Test262.AsyncFromSync.rejection_then_next
#print axioms JsProof.Test262.AsyncFromSync.return_then_next
#print axioms JsProof.Test262.AsyncFromSync.Payload.value
#print axioms JsProof.Test262.AsyncFromSync.Result.outcome
#print axioms JsProof.Test262.AsyncFromSync.Wait.outcome
#print axioms JsProof.Test262.AsyncFromSync.Message
#print axioms JsProof.Test262.AsyncFromSync.Trace
#print axioms JsProof.Test262.AsyncFromSync.Machine
#print axioms JsProof.Test262.AsyncFromSync.Job
#print axioms JsProof.Test262.AsyncFromSync.Machine.pop
#print axioms JsProof.Test262.AsyncFromSync.Machine.settle
#print axioms JsProof.Test262.AsyncFromSync.Machine.link
#print axioms JsProof.Test262.AsyncFromSync.Machine.suspend
#print axioms JsProof.Test262.AsyncFromSync.drive
#print axioms JsProof.Test262.AsyncFromSync.Machine.submit
#print axioms JsProof.Test262.AsyncFromSync.Machine.request
#print axioms JsProof.Test262.AsyncFromSync.Machine.resume
#print axioms JsProof.Test262.AsyncFromSync.Machine.answer
#print axioms JsProof.Test262.AsyncFromSync.Client
#print axioms JsProof.Test262.AsyncFromSync.dispatch
#print axioms JsProof.Test262.AsyncFromSync.engine
#print axioms JsProof.Test262.AsyncFromSync.Payload.fulfillable
#print axioms JsProof.Test262.AsyncFromSync.Result.supported
#print axioms JsProof.Test262.AsyncFromSync.Wait.supported
#print axioms JsProof.Test262.AsyncFromSync.fresh_objects
#print axioms JsProof.Test262.AsyncFromSync.suspend_fifo
#print axioms JsProof.Test262.AsyncFromSync.complete_fifo
#print axioms JsProof.Test262.AsyncFromSync.no_concurrent
#print axioms JsProof.Test262.AsyncFromSync.no_cross_resume
#print axioms JsProof.Test262.AsyncFromSync.resume_matches
#print axioms JsProof.Test262.AsyncFromSync.Field
#print axioms JsProof.Test262.AsyncFromSync.Prototype
#print axioms JsProof.Test262.AsyncFromSync.View
#print axioms JsProof.Test262.AsyncFromSync.view
#print axioms JsProof.Test262.AsyncFromSync.View.get
#print axioms JsProof.Test262.AsyncFromSync.own_fields
#print axioms JsProof.Test262.AsyncFromSync.Payload.isTypeError
#print axioms JsProof.Test262.AsyncFromSync.Observation
#print axioms JsProof.Test262.AsyncFromSync.Observation.ok
#print axioms JsProof.Test262.AsyncFromSync.Observation.good
#print axioms JsProof.Test262.AsyncFromSync.Observation.ok_iff
#print axioms JsProof.Test262.AsyncFromSync.Expect
#print axioms JsProof.Test262.AsyncFromSync.checkValue
#print axioms JsProof.Test262.AsyncFromSync.checkDone
#print axioms JsProof.Test262.AsyncFromSync.Expect.observe
#print axioms JsProof.Test262.AsyncFromSync.Expect.expected
#print axioms JsProof.Test262.AsyncFromSync.completed_checks
#print axioms JsProof.Test262.AsyncFromSync.shape_checks
#print axioms JsProof.Test262.AsyncFromSync.Use
#print axioms JsProof.Test262.AsyncFromSync.Program
#print axioms JsProof.Test262.AsyncFromSync.Program.asynchronous
#print axioms JsProof.Test262.AsyncFromSync.Program.expected
#print axioms JsProof.Test262.AsyncFromSync.Program.reports
#print axioms JsProof.Test262.AsyncFromSync.Kind
#print axioms JsProof.Test262.AsyncFromSync.ClientLog
#print axioms JsProof.Test262.AsyncFromSync.World
#print axioms JsProof.Test262.AsyncFromSync.next
#print axioms JsProof.Test262.AsyncFromSync.unit
#print axioms JsProof.Test262.AsyncFromSync.chain
#print axioms JsProof.Test262.AsyncFromSync.notice
#print axioms JsProof.Test262.AsyncFromSync.record
#print axioms JsProof.Test262.AsyncFromSync.runChecks
#print axioms JsProof.Test262.AsyncFromSync.handle
#print axioms JsProof.Test262.AsyncFromSync.Program.start
#print axioms JsProof.Test262.AsyncFromSync.Program.machine
#print axioms JsProof.Test262.AsyncFromSync.Program.reactions
#print axioms JsProof.Test262.AsyncFromSync.Program.requests
#print axioms JsProof.Test262.AsyncFromSync.plan
#print axioms JsProof.Test262.AsyncFromSync.Program.steps
#print axioms JsProof.Test262.AsyncFromSync.Trace.request
#print axioms JsProof.Test262.AsyncFromSync.Trace.event
#print axioms JsProof.Test262.AsyncFromSync.World.requests
#print axioms JsProof.Test262.AsyncFromSync.World.events
#print axioms JsProof.Test262.AsyncFromSync.World.results
#print axioms JsProof.Test262.AsyncFromSync.Program.expectedPhase
#print axioms JsProof.Test262.AsyncFromSync.Expect.reply
#print axioms JsProof.Test262.AsyncFromSync.nestedReplies
#print axioms JsProof.Test262.AsyncFromSync.replies
#print axioms JsProof.Test262.AsyncFromSync.nested_replies
#print axioms JsProof.Test262.AsyncFromSync.Program.post
#print axioms JsProof.Test262.AsyncFromSync.Post
#print axioms JsProof.Test262.AsyncFromSync.Program.post_iff
#print axioms JsProof.Test262.AsyncFromSync.Program.checkWithin
#print axioms JsProof.Test262.AsyncFromSync.Program.check
#print axioms JsProof.Test262.AsyncFromSync.Program.Pass
#print axioms JsProof.Test262.AsyncFromSync.Program.check_iff
#print axioms JsProof.Test262.AsyncFromSync.Program.sound
#print axioms JsProof.Test262.AsyncFromSync.Program.unique
#print axioms JsProof.Test262.AsyncFromSync.Tokens
#print axioms JsProof.Test262.AsyncFromSync.lexAll
#print axioms JsProof.Test262.AsyncFromSync.scanned
#print axioms JsProof.Test262.AsyncFromSync.take
#print axioms JsProof.Test262.AsyncFromSync.tight
#print axioms JsProof.Test262.AsyncFromSync.start
#print axioms JsProof.Test262.AsyncFromSync.finish
#print axioms JsProof.Test262.AsyncFromSync.textToken
#print axioms JsProof.Test262.AsyncFromSync.numberToken
#print axioms JsProof.Test262.AsyncFromSync.booleanToken
#print axioms JsProof.Test262.AsyncFromSync.optionalComma
#print axioms JsProof.Test262.AsyncFromSync.endObject
#print axioms JsProof.Test262.AsyncFromSync.endFunction
#print axioms JsProof.Test262.AsyncFromSync.message
#print axioms JsProof.Test262.AsyncFromSync.assertionEnd
#print axioms JsProof.Test262.AsyncFromSync.errorDeclaration
#print axioms JsProof.Test262.AsyncFromSync.throwSaved
#print axioms JsProof.Test262.AsyncFromSync.throwTest
#print axioms JsProof.Test262.AsyncFromSync.readWrapper
#print axioms JsProof.Test262.AsyncFromSync.readRecord
#print axioms JsProof.Test262.AsyncFromSync.readMethod
#print axioms JsProof.Test262.AsyncFromSync.readExtra
#print axioms JsProof.Test262.AsyncFromSync.readObject
#print axioms JsProof.Test262.AsyncFromSync.syncGenerator
#print axioms JsProof.Test262.AsyncFromSync.generatorEnd
#print axioms JsProof.Test262.AsyncFromSync.readGenerator
#print axioms JsProof.Test262.AsyncFromSync.readDelegate
#print axioms JsProof.Test262.AsyncFromSync.readSource
#print axioms JsProof.Test262.AsyncFromSync.interrupted
#print axioms JsProof.Test262.AsyncFromSync.same
#print axioms JsProof.Test262.AsyncFromSync.resultValue
#print axioms JsProof.Test262.AsyncFromSync.ownCheck
#print axioms JsProof.Test262.AsyncFromSync.shapeChecks
#print axioms JsProof.Test262.AsyncFromSync.bindingValue
#print axioms JsProof.Test262.AsyncFromSync.fulfilled
#print axioms JsProof.Test262.AsyncFromSync.rejectedChecks
#print axioms JsProof.Test262.AsyncFromSync.notifyTail
#print axioms JsProof.Test262.AsyncFromSync.rescueTail
#print axioms JsProof.Test262.AsyncFromSync.activeThen
#print axioms JsProof.Test262.AsyncFromSync.again
#print axioms JsProof.Test262.AsyncFromSync.readHandler
#print axioms JsProof.Test262.AsyncFromSync.declareVal
#print axioms JsProof.Test262.AsyncFromSync.readRequest
#print axioms JsProof.Test262.AsyncFromSync.readNested
#print axioms JsProof.Test262.AsyncFromSync.readClient
#print axioms JsProof.Test262.AsyncFromSync.parse
#print axioms JsProof.Test262.AsyncFromSync.checkFor
#print axioms JsProof.Test262.AsyncFromSync.mode
#print axioms JsProof.Test262.AsyncFromSync.Pass
#print axioms JsProof.Test262.AsyncFromSync.pass
#print axioms JsProof.Test262.AsyncFromSync.Pass.observed
#print axioms JsProof.Test262.AsyncFromSync.Post.nested
#print axioms JsProof.Test262.AsyncFromSync.separated
