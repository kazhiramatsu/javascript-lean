import Test262Reflexivity
import Test262AsyncGeneratorRequests

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AsyncGeneratorRequests.Tests

private def read (helper : Bool) (src : String) : Option Program := do
  let .ok ts := lexAll src | none
  parse helper ts

private def src_wrong := "var order = 0;\nasync function* g() { yield 4; yield 5; }\nvar iter = g();\nvar item1 = iter.next();\nvar item2 = iter.next();\nvar item3 = iter.next();\nvar resolvedorder = 0;\nPromise.all([\n  item1.then(function(result) {\n    resolvedorder++;\n    assert.sameValue(resolvedorder, 3);\n    assert.sameValue(result.value, 4);\n    assert.sameValue(result.done, false);\n  }),\n  item2.then(function(result) {\n    resolvedorder++;\n    assert.sameValue(resolvedorder, 2);\n    assert.sameValue(result.value, 5);\n    assert.sameValue(result.done, false);\n  }),\n  item3.then(function(result) {\n    resolvedorder++;\n    assert.sameValue(resolvedorder, 3);\n    assert.sameValue(result.value, undefined);\n    assert.sameValue(result.done, true);\n  })\n]).then(function() { $DONE(); }, $DONE);\n"
private def src_middle := "var yieldorder = 0;\nvar resolveLatePromise;\nfunction resolveLater() {\n  return new Promise(resolve => { resolveLatePromise = resolve; });\n}\nasync function* g() { yield resolveLater(); yield ++yieldorder; }\nvar iter = g();\nassert.sameValue(yieldorder, 0);\nvar item1 = iter.next();\nvar item2 = iter.next();\nvar item3 = iter.next();\nasync function awaitnexts() {\n  assert.sameValue((await item2).value, 2);\n  assert.sameValue(yieldorder, 2);\n  assert.sameValue((await item1).value, 1);\n  assert.sameValue((await item3).value, undefined);\n}\nasyncTest(awaitnexts);\nresolveLatePromise(++yieldorder);\n"

private def middleFirst : Program := .waiting (tick 0) (tick 2)
  ⟨⟨.second,tick 2⟩,⟨.first,tick 1⟩,⟨.third,.undef⟩⟩

private def wrongOrder : Program := .joined (.literal ⟨tick 4,tick 5⟩)
  ⟨⟨.first,⟨tick 3,tick 4,false⟩⟩,⟨.second,⟨tick 2,tick 5,false⟩⟩,
    ⟨.third,⟨tick 3,.undef,true⟩⟩⟩

theorem middle : read true src_middle = some middleFirst := by kernel_rfl
theorem helper_required : read false src_middle = none := by kernel_rfl
theorem helper_extra : read true src_wrong = none := by kernel_rfl
theorem wrong : read false src_wrong = some wrongOrder := by kernel_rfl
theorem accepts_middle : middleFirst.Passes := middleFirst.check_iff.mp (by kernel_rfl)
theorem rejects_order : ¬ wrongOrder.Passes := Program.refuted (by kernel_rfl)
theorem second_counter :
    ¬ (Program.waiting (tick 0) (tick 1)
      ⟨⟨.second,tick 2⟩,⟨.first,tick 1⟩,⟨.third,.undef⟩⟩).Passes :=
  Program.refuted (by kernel_rfl)

theorem read_and_resolve :
    (middleFirst.driver.run 6).map (fun t =>
      (t.data.actor.stream.buffer.delivered.map Prod.fst,
        t.data.actor.log.reads.map Prod.fst,t.data.actor.stream.counter)) =
      some ([0,2,3],[2,0,3],2) := by kernel_rfl

theorem clients_continue :
    (wrongOrder.driver.run 9).map (fun t =>
      (t.data.actor.log.order,t.data.actor.log.reports,t.data.actor.log.witnesses.length)) =
      some (3,[Async.Value.testError 4],7) := by kernel_rfl

theorem trailing : read true (src_middle ++ "$DONE();") = none := by kernel_rfl

private def acceptsWatch (src : String) : Bool := Id.run do
  let .ok ts := lexAll src | return false
  return (Read.watch ts).isSome

theorem postfix_line :
    acceptsWatch "item1.then(function(result){resolvedorder\n++;assert.sameValue(resolvedorder,1);assert.sameValue(result.value,4);assert.sameValue(result.done,false);})" =
      false := by kernel_rfl

theorem duplicate :
    covered [.produce 0,.produce 0] [.produce 0,.produce 1] = false := by kernel_rfl

end JsProof.Test262.AsyncGeneratorRequests.Tests

#print axioms JsProof.Test262.AsyncGeneratorRequests.Tokens
#print axioms JsProof.Test262.AsyncGeneratorRequests.Reader
#print axioms JsProof.Test262.AsyncGeneratorRequests.lexAll
#print axioms JsProof.Test262.AsyncGeneratorRequests.Response
#print axioms JsProof.Test262.AsyncGeneratorRequests.Pair
#print axioms JsProof.Test262.AsyncGeneratorRequests.Producer
#print axioms JsProof.Test262.AsyncGeneratorRequests.Item
#print axioms JsProof.Test262.AsyncGeneratorRequests.Fields
#print axioms JsProof.Test262.AsyncGeneratorRequests.Watch
#print axioms JsProof.Test262.AsyncGeneratorRequests.Selection
#print axioms JsProof.Test262.AsyncGeneratorRequests.Triple
#print axioms JsProof.Test262.AsyncGeneratorRequests.Program
#print axioms JsProof.Test262.AsyncGeneratorRequests.Program.helper
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.generator
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.literals
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.deferred
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.source
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.iterator
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.request
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.submission
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.submissions
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.item
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.callback
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.fields
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.watch
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.release
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.joined
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.counter
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.selection
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.waiting
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.ordered
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.catchDone
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.statement
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.internal
#print axioms JsProof.Test262.AsyncGeneratorRequests.Read.nested
#print axioms JsProof.Test262.AsyncGeneratorRequests.parse
#print axioms JsProof.Test262.AsyncGeneratorRequests.parsed
#print axioms JsProof.Test262.AsyncGeneratorRequests.Record
#print axioms JsProof.Test262.AsyncGeneratorRequests.Buffer
#print axioms JsProof.Test262.AsyncGeneratorRequests.Buffer.Ordered
#print axioms JsProof.Test262.AsyncGeneratorRequests.Buffer.push
#print axioms JsProof.Test262.AsyncGeneratorRequests.Buffer.reply
#print axioms JsProof.Test262.AsyncGeneratorRequests.ended
#print axioms JsProof.Test262.AsyncGeneratorRequests.Buffer.close
#print axioms JsProof.Test262.AsyncGeneratorRequests.Buffer.find
#print axioms JsProof.Test262.AsyncGeneratorRequests.Buffer.Ordered.initial
#print axioms JsProof.Test262.AsyncGeneratorRequests.Buffer.Ordered.push
#print axioms JsProof.Test262.AsyncGeneratorRequests.Buffer.Ordered.reply
#print axioms JsProof.Test262.AsyncGeneratorRequests.Buffer.finished
#print axioms JsProof.Test262.AsyncGeneratorRequests.Buffer.Ordered.close
#print axioms JsProof.Test262.AsyncGeneratorRequests.Buffer.Ordered.drained
#print axioms JsProof.Test262.AsyncGeneratorRequests.Site
#print axioms JsProof.Test262.AsyncGeneratorRequests.Terminal
#print axioms JsProof.Test262.AsyncGeneratorRequests.Role
#print axioms JsProof.Test262.AsyncGeneratorRequests.Expect
#print axioms JsProof.Test262.AsyncGeneratorRequests.SelectionJob
#print axioms JsProof.Test262.AsyncGeneratorRequests.Tag
#print axioms JsProof.Test262.AsyncGeneratorRequests.Job
#print axioms JsProof.Test262.AsyncGeneratorRequests.Ops
#print axioms JsProof.Test262.AsyncGeneratorRequests.site
#print axioms JsProof.Test262.AsyncGeneratorRequests.Program.sites
#print axioms JsProof.Test262.AsyncGeneratorRequests.YieldExpr
#print axioms JsProof.Test262.AsyncGeneratorRequests.Producer.body
#print axioms JsProof.Test262.AsyncGeneratorRequests.Stream
#print axioms JsProof.Test262.AsyncGeneratorRequests.initial
#print axioms JsProof.Test262.AsyncGeneratorRequests.Stream.enqueue
#print axioms JsProof.Test262.AsyncGeneratorRequests.scalar
#print axioms JsProof.Test262.AsyncGeneratorRequests.settle
#print axioms JsProof.Test262.AsyncGeneratorRequests.pauseScalar
#print axioms JsProof.Test262.AsyncGeneratorRequests.Stream.suspend
#print axioms JsProof.Test262.AsyncGeneratorRequests.Stream.pump
#print axioms JsProof.Test262.AsyncGeneratorRequests.Stream.submit
#print axioms JsProof.Test262.AsyncGeneratorRequests.Stream.complete
#print axioms JsProof.Test262.AsyncGeneratorRequests.Stream.resume
#print axioms JsProof.Test262.AsyncGeneratorRequests.Stream.release
#print axioms JsProof.Test262.AsyncGeneratorRequests.Stream.Ordered
#print axioms JsProof.Test262.AsyncGeneratorRequests.initialized
#print axioms JsProof.Test262.AsyncGeneratorRequests.Stream.Ordered.enqueue
#print axioms JsProof.Test262.AsyncGeneratorRequests.Stream.Ordered.pump
#print axioms JsProof.Test262.AsyncGeneratorRequests.Stream.busy
#print axioms JsProof.Test262.AsyncGeneratorRequests.Stream.Ordered.submit
#print axioms JsProof.Test262.AsyncGeneratorRequests.Stream.Ordered.resume
#print axioms JsProof.Test262.AsyncGeneratorRequests.Stream.Ordered.release
#print axioms JsProof.Test262.AsyncGeneratorRequests.Stream.release_deferred
#print axioms JsProof.Test262.AsyncGeneratorRequests.Check
#print axioms JsProof.Test262.AsyncGeneratorRequests.Check.ok
#print axioms JsProof.Test262.AsyncGeneratorRequests.passed
#print axioms JsProof.Test262.AsyncGeneratorRequests.observed
#print axioms JsProof.Test262.AsyncGeneratorRequests.observed_ok
#print axioms JsProof.Test262.AsyncGeneratorRequests.passed_iff
#print axioms JsProof.Test262.AsyncGeneratorRequests.Log
#print axioms JsProof.Test262.AsyncGeneratorRequests.Log.append
#print axioms JsProof.Test262.AsyncGeneratorRequests.Log.read
#print axioms JsProof.Test262.AsyncGeneratorRequests.Log.record
#print axioms JsProof.Test262.AsyncGeneratorRequests.Actor
#print axioms JsProof.Test262.AsyncGeneratorRequests.Batch
#print axioms JsProof.Test262.AsyncGeneratorRequests.Fields.tests
#print axioms JsProof.Test262.AsyncGeneratorRequests.SelectionJob.tests
#print axioms JsProof.Test262.AsyncGeneratorRequests.Role.tests
#print axioms JsProof.Test262.AsyncGeneratorRequests.Item.promise
#print axioms JsProof.Test262.AsyncGeneratorRequests.watch
#print axioms JsProof.Test262.AsyncGeneratorRequests.listen
#print axioms JsProof.Test262.AsyncGeneratorRequests.finish
#print axioms JsProof.Test262.AsyncGeneratorRequests.collect
#print axioms JsProof.Test262.AsyncGeneratorRequests.aggregate
#print axioms JsProof.Test262.AsyncGeneratorRequests.Selection.job
#print axioms JsProof.Test262.AsyncGeneratorRequests.awaitValues
#print axioms JsProof.Test262.AsyncGeneratorRequests.awaitClient
#print axioms JsProof.Test262.AsyncGeneratorRequests.eager
#print axioms JsProof.Test262.AsyncGeneratorRequests.eager_pending
#print axioms JsProof.Test262.AsyncGeneratorRequests.eager_ordered
#print axioms JsProof.Test262.AsyncGeneratorRequests.eager_waits
#print axioms JsProof.Test262.AsyncGeneratorRequests.beginJoined
#print axioms JsProof.Test262.AsyncGeneratorRequests.beginWaiting
#print axioms JsProof.Test262.AsyncGeneratorRequests.operating
#print axioms JsProof.Test262.AsyncGeneratorRequests.beginNested
#print axioms JsProof.Test262.AsyncGeneratorRequests.Program.start
#print axioms JsProof.Test262.AsyncGeneratorRequests.inner_waits
#print axioms JsProof.Test262.AsyncGeneratorRequests.nested_ready
#print axioms JsProof.Test262.AsyncGeneratorRequests.Program.ordered
#print axioms JsProof.Test262.AsyncGeneratorRequests.nextId
#print axioms JsProof.Test262.AsyncGeneratorRequests.nextWatch
#print axioms JsProof.Test262.AsyncGeneratorRequests.mismatch
#print axioms JsProof.Test262.AsyncGeneratorRequests.callback
#print axioms JsProof.Test262.AsyncGeneratorRequests.selected
#print axioms JsProof.Test262.AsyncGeneratorRequests.gather
#print axioms JsProof.Test262.AsyncGeneratorRequests.report
#print axioms JsProof.Test262.AsyncGeneratorRequests.inspect
#print axioms JsProof.Test262.AsyncGeneratorRequests.dispatch
#print axioms JsProof.Test262.AsyncGeneratorRequests.actor_ordered
#print axioms JsProof.Test262.AsyncGeneratorRequests.callback_ordered
#print axioms JsProof.Test262.AsyncGeneratorRequests.selected_ordered
#print axioms JsProof.Test262.AsyncGeneratorRequests.dispatch_ordered
#print axioms JsProof.Test262.AsyncGeneratorRequests.extract
#print axioms JsProof.Test262.AsyncGeneratorRequests.covered
#print axioms JsProof.Test262.AsyncGeneratorRequests.extracted
#print axioms JsProof.Test262.AsyncGeneratorRequests.covered_order
#print axioms JsProof.Test262.AsyncGeneratorRequests.State
#print axioms JsProof.Test262.AsyncGeneratorRequests.World
#print axioms JsProof.Test262.AsyncGeneratorRequests.launch
#print axioms JsProof.Test262.AsyncGeneratorRequests.advance
#print axioms JsProof.Test262.AsyncGeneratorRequests.Program.accept
#print axioms JsProof.Test262.AsyncGeneratorRequests.Program.driver
#print axioms JsProof.Test262.AsyncGeneratorRequests.Program.Passes
#print axioms JsProof.Test262.AsyncGeneratorRequests.Program.check
#print axioms JsProof.Test262.AsyncGeneratorRequests.shown
#print axioms JsProof.Test262.AsyncGeneratorRequests.tick
#print axioms JsProof.Test262.AsyncGeneratorRequests.afterFirst
#print axioms JsProof.Test262.AsyncGeneratorRequests.reentrant_active
#print axioms JsProof.Test262.AsyncGeneratorRequests.reentrant_done
#print axioms JsProof.Test262.AsyncGeneratorRequests.deferred_first
#print axioms JsProof.Test262.AsyncGeneratorRequests.eager_done
#print axioms JsProof.Test262.AsyncGeneratorRequests.Completed
#print axioms JsProof.Test262.AsyncGeneratorRequests.recorded
#print axioms JsProof.Test262.AsyncGeneratorRequests.empty_of_isEmpty
#print axioms JsProof.Test262.AsyncGeneratorRequests.completed
#print axioms JsProof.Test262.AsyncGeneratorRequests.Completed.cost
#print axioms JsProof.Test262.AsyncGeneratorRequests.Program.schedule
#print axioms JsProof.Test262.AsyncGeneratorRequests.Program.distinct
#print axioms JsProof.Test262.AsyncGeneratorRequests.site_distinct
#print axioms JsProof.Test262.AsyncGeneratorRequests.Completed.once
#print axioms JsProof.Test262.AsyncGeneratorRequests.Program.check_iff
#print axioms JsProof.Test262.AsyncGeneratorRequests.Program.refuted
#print axioms JsProof.Test262.AsyncGeneratorRequests.Program.failed
#print axioms JsProof.Test262.AsyncGeneratorRequests.Evidence
#print axioms JsProof.Test262.AsyncGeneratorRequests.Program.evidence
#print axioms JsProof.Test262.AsyncGeneratorRequests.Evidence.unique
#print axioms JsProof.Test262.AsyncGeneratorRequests.Evidence.preserved
#print axioms JsProof.Test262.AsyncGeneratorRequests.Pass
#print axioms JsProof.Test262.AsyncGeneratorRequests.pass
#print axioms JsProof.Test262.AsyncGeneratorRequests.pass_iff
#print axioms JsProof.Test262.AsyncGeneratorRequests.Pass.evidence
#print axioms JsProof.Test262.AsyncGeneratorRequests.Tests.middle
#print axioms JsProof.Test262.AsyncGeneratorRequests.Tests.helper_required
#print axioms JsProof.Test262.AsyncGeneratorRequests.Tests.helper_extra
#print axioms JsProof.Test262.AsyncGeneratorRequests.Tests.wrong
#print axioms JsProof.Test262.AsyncGeneratorRequests.Tests.accepts_middle
#print axioms JsProof.Test262.AsyncGeneratorRequests.Tests.rejects_order
#print axioms JsProof.Test262.AsyncGeneratorRequests.Tests.second_counter
#print axioms JsProof.Test262.AsyncGeneratorRequests.Tests.read_and_resolve
#print axioms JsProof.Test262.AsyncGeneratorRequests.Tests.clients_continue
#print axioms JsProof.Test262.AsyncGeneratorRequests.Tests.trailing
#print axioms JsProof.Test262.AsyncGeneratorRequests.Tests.postfix_line
#print axioms JsProof.Test262.AsyncGeneratorRequests.Tests.duplicate
