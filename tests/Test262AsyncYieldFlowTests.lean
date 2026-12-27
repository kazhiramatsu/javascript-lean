import Test262AsyncYieldFlow
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AsyncYieldFlow.Tests


def accepted (ctor : Bool) (body : String) : Bool :=
  match lexAll body with
  | .ok ts =>
    match parse ts with
    | some p => check ctor p
    | none => false
  | _ => false

def item (value done notify : String) : String :=
  "iter.next().then(function(result){assert.sameValue(result.value," ++ value ++
  ");assert.sameValue(result.done," ++ done ++ ");}).then(" ++ notify ++ ",$DONE);"

def nestedSource (middle : String) : String :=
  "var g=async function*(){yield yield 7;};var iter=g();" ++
  item "7" "false" "undefined" ++ item middle "false" "undefined" ++
  item "undefined" "true" "$DONE"

def resolvingSource (v : String) : String :=
  "var thenable={then:function(resolve){resolve(resolve);},};" ++
  "var iter=(async function*(){yield thenable;}());" ++
  "iter.next().then(function(result){var resolve=result.value;" ++
  "assert(!isConstructor(resolve));assert.sameValue(resolve.length," ++ v ++
  ");assert.sameValue(resolve.name,'');}).then($DONE,$DONE);"

theorem nextTwice : accepted false (nestedSource "undefined") = true := by kernel_rfl
theorem callable : accepted true (resolvingSource "1") = true := by kernel_rfl

theorem wrongMiddle : accepted false (nestedSource "7") = false := by kernel_rfl

theorem wrongLength : accepted true (resolvingSource "2") = false := by kernel_rfl

theorem missingInclude : accepted false (resolvingSource "1") = false := by kernel_rfl

theorem extraCompletion : accepted false (nestedSource "undefined" ++ "$DONE();") =
    false := by kernel_rfl

theorem unmatchedAwait : accepted false
    ("var iter=(async function*(){yield await 7;})();" ++ item "7" "false" "undefined") =
    false := by kernel_rfl

def sourceWithBreak (gap : String) :=
  "var g=async function*(){yield" ++ gap ++ "7;};var iter=g();" ++
    item "undefined" "false" "undefined" ++ item "undefined" "true" "$DONE"

theorem insertion : accepted false (sourceWithBreak "/*\r\n*/") = true := by kernel_rfl

theorem sameLine : accepted false (sourceWithBreak "/* gap */") = false := by kernel_rfl

theorem absentTail : accepted false
    ("var g=async function*(){yield\n5;};var iter=g();" ++ item "undefined" "false" "undefined" ++
      item "undefined" "true" "undefined") = false := by kernel_rfl

theorem priorSuccess : accepted false
    ("var g=async function*(){yield\n5;};var iter=g();" ++ item "undefined" "false" "$DONE" ++
      item "undefined" "true" "$DONE") = false := by kernel_rfl

theorem callThenable : order (.awaiting .thenable .undef) =
    [.thenCall,.operand,.yieldValue 0,.inspect 0,.inspect 1,.notify 0,.notify 1] := rfl

theorem literalAwaits : waits (.awaiting .literal .null) = 2 := rfl

theorem nestedMarks :
    order (.nested .undef) =
      [.yieldValue 0,.inspect 0,.yieldValue 1,.notify 0,.inspect 1,.inspect 2,.notify 1,.notify 2] :=
  rfl

theorem settlingSelf : Resolver.resolve.value ≠ Resolver.reject.value := by
  intro eq; cases eq


end JsProof.Test262.AsyncYieldFlow.Tests

#print axioms JsProof.Test262.AsyncYieldFlow.Value
#print axioms JsProof.Test262.AsyncYieldFlow.undef
#print axioms JsProof.Test262.AsyncYieldFlow.Resolver
#print axioms JsProof.Test262.AsyncYieldFlow.Resolver.value
#print axioms JsProof.Test262.AsyncYieldFlow.metadata
#print axioms JsProof.Test262.AsyncYieldFlow.resolver_metadata
#print axioms JsProof.Test262.AsyncYieldFlow.Reply
#print axioms JsProof.Test262.AsyncYieldFlow.Expect
#print axioms JsProof.Test262.AsyncYieldFlow.Expect.agrees
#print axioms JsProof.Test262.AsyncYieldFlow.agrees_iff
#print axioms JsProof.Test262.AsyncYieldFlow.Client
#print axioms JsProof.Test262.AsyncYieldFlow.Input
#print axioms JsProof.Test262.AsyncYieldFlow.Body
#print axioms JsProof.Test262.AsyncYieldFlow.Program
#print axioms JsProof.Test262.AsyncYieldFlow.helper
#print axioms JsProof.Test262.AsyncYieldFlow.yields
#print axioms JsProof.Test262.AsyncYieldFlow.endReply
#print axioms JsProof.Test262.AsyncYieldFlow.replies
#print axioms JsProof.Test262.AsyncYieldFlow.waits
#print axioms JsProof.Test262.AsyncYieldFlow.budget
#print axioms JsProof.Test262.AsyncYieldFlow.After
#print axioms JsProof.Test262.AsyncYieldFlow.Await
#print axioms JsProof.Test262.AsyncYieldFlow.Task
#print axioms JsProof.Test262.AsyncYieldFlow.Event
#print axioms JsProof.Test262.AsyncYieldFlow.Job
#print axioms JsProof.Test262.AsyncYieldFlow.Ops
#print axioms JsProof.Test262.AsyncYieldFlow.mark
#print axioms JsProof.Test262.AsyncYieldFlow.Log
#print axioms JsProof.Test262.AsyncYieldFlow.Driver
#print axioms JsProof.Test262.AsyncYieldFlow.World
#print axioms JsProof.Test262.AsyncYieldFlow.Batch
#print axioms JsProof.Test262.AsyncYieldFlow.request
#print axioms JsProof.Test262.AsyncYieldFlow.result
#print axioms JsProof.Test262.AsyncYieldFlow.innerResult
#print axioms JsProof.Test262.AsyncYieldFlow.subscriptions
#print axioms JsProof.Test262.AsyncYieldFlow.immediate
#print axioms JsProof.Test262.AsyncYieldFlow.deferred
#print axioms JsProof.Test262.AsyncYieldFlow.begin
#print axioms JsProof.Test262.AsyncYieldFlow.start
#print axioms JsProof.Test262.AsyncYieldFlow.settled
#print axioms JsProof.Test262.AsyncYieldFlow.complete
#print axioms JsProof.Test262.AsyncYieldFlow.advance
#print axioms JsProof.Test262.AsyncYieldFlow.replyAt
#print axioms JsProof.Test262.AsyncYieldFlow.inspect
#print axioms JsProof.Test262.AsyncYieldFlow.notification
#print axioms JsProof.Test262.AsyncYieldFlow.dispatch
#print axioms JsProof.Test262.AsyncYieldFlow.handle
#print axioms JsProof.Test262.AsyncYieldFlow.reportPair
#print axioms JsProof.Test262.AsyncYieldFlow.order
#print axioms JsProof.Test262.AsyncYieldFlow.suspended
#print axioms JsProof.Test262.AsyncYieldFlow.accepts
#print axioms JsProof.Test262.AsyncYieldFlow.driver
#print axioms JsProof.Test262.AsyncYieldFlow.check
#print axioms JsProof.Test262.AsyncYieldFlow.errors_delivered
#print axioms JsProof.Test262.AsyncYieldFlow.cannot_hide
#print axioms JsProof.Test262.AsyncYieldFlow.order_length
#print axioms JsProof.Test262.AsyncYieldFlow.Executed
#print axioms JsProof.Test262.AsyncYieldFlow.initial
#print axioms JsProof.Test262.AsyncYieldFlow.step_mark
#print axioms JsProof.Test262.AsyncYieldFlow.execution
#print axioms JsProof.Test262.AsyncYieldFlow.job_count
#print axioms JsProof.Test262.AsyncYieldFlow.exact_fuel
#print axioms JsProof.Test262.AsyncYieldFlow.check_iff
#print axioms JsProof.Test262.AsyncYieldFlow.Tokens
#print axioms JsProof.Test262.AsyncYieldFlow.lexAll
#print axioms JsProof.Test262.AsyncYieldFlow.datum
#print axioms JsProof.Test262.AsyncYieldFlow.bit
#print axioms JsProof.Test262.AsyncYieldFlow.same
#print axioms JsProof.Test262.AsyncYieldFlow.message
#print axioms JsProof.Test262.AsyncYieldFlow.calls
#print axioms JsProof.Test262.AsyncYieldFlow.tail
#print axioms JsProof.Test262.AsyncYieldFlow.finish
#print axioms JsProof.Test262.AsyncYieldFlow.response
#print axioms JsProof.Test262.AsyncYieldFlow.responses
#print axioms JsProof.Test262.AsyncYieldFlow.readClients
#print axioms JsProof.Test262.AsyncYieldFlow.resolverName
#print axioms JsProof.Test262.AsyncYieldFlow.callback
#print axioms JsProof.Test262.AsyncYieldFlow.generatorStart
#print axioms JsProof.Test262.AsyncYieldFlow.assigned
#print axioms JsProof.Test262.AsyncYieldFlow.inlineStart
#print axioms JsProof.Test262.AsyncYieldFlow.inlineEnd
#print axioms JsProof.Test262.AsyncYieldFlow.awaitValue
#print axioms JsProof.Test262.AsyncYieldFlow.thenable
#print axioms JsProof.Test262.AsyncYieldFlow.iterator
#print axioms JsProof.Test262.AsyncYieldFlow.generatorEnd
#print axioms JsProof.Test262.AsyncYieldFlow.nested
#print axioms JsProof.Test262.AsyncYieldFlow.pair
#print axioms JsProof.Test262.AsyncYieldFlow.delegate
#print axioms JsProof.Test262.AsyncYieldFlow.parse
#print axioms JsProof.Test262.AsyncYieldFlow.Pass
#print axioms JsProof.Test262.AsyncYieldFlow.pass
#print axioms JsProof.Test262.AsyncYieldFlow.Pass.replay
#print axioms JsProof.Test262.AsyncYieldFlow.Pass.fifo
#print axioms JsProof.Test262.AsyncYieldFlow.Tests.nextTwice
#print axioms JsProof.Test262.AsyncYieldFlow.Tests.callable
#print axioms JsProof.Test262.AsyncYieldFlow.Tests.wrongMiddle
#print axioms JsProof.Test262.AsyncYieldFlow.Tests.wrongLength
#print axioms JsProof.Test262.AsyncYieldFlow.Tests.missingInclude
#print axioms JsProof.Test262.AsyncYieldFlow.Tests.extraCompletion
#print axioms JsProof.Test262.AsyncYieldFlow.Tests.unmatchedAwait
#print axioms JsProof.Test262.AsyncYieldFlow.Tests.insertion
#print axioms JsProof.Test262.AsyncYieldFlow.Tests.sameLine
#print axioms JsProof.Test262.AsyncYieldFlow.Tests.absentTail
#print axioms JsProof.Test262.AsyncYieldFlow.Tests.priorSuccess
#print axioms JsProof.Test262.AsyncYieldFlow.Tests.callThenable
#print axioms JsProof.Test262.AsyncYieldFlow.Tests.literalAwaits
#print axioms JsProof.Test262.AsyncYieldFlow.Tests.nestedMarks
#print axioms JsProof.Test262.AsyncYieldFlow.Tests.settlingSelf
