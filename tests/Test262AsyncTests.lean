import Test262Reflexivity
import Test262Async
import Test262AsyncOrder

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.Async.Tests
open Values


private def read (source : String) : Option Program := do
  let .ok ts := lexAll source | none
  parse ts

private def status (source : String) (fuel : Nat := 128) : Option Verdict := do
  let p ← read source
  let (m,s) ← p.run fuel
  return verdict m s

theorem status_refutes {source : String} {v : Verdict} {p : Program}
    (parsed : read source = some p) (observed : status source = some v)
    (bad : v ≠ .complete) : ¬ p.Passes := by
  unfold status at observed
  rw [parsed] at observed
  change (p.run 128 >>= fun pair => some (verdict pair.1 pair.2)) = _ at observed
  cases run : p.run 128 with
  | none => rw [run] at observed; cases observed
  | some pair =>
    obtain ⟨m,s⟩ := pair
    rw [run] at observed
    cases observed
    exact Program.refute run bad

private def events (source : String) : Option (List Event) := do
  let p ← read source
  let (_,s) ← p.run 128
  return s.trace

private def fv (n : Nat) := Outcome.fulfilled (.scalar (.number (Number.ofNat n)))

private def fifo := "var x = 0;\nasync function f() {\n  x = 1;\n  await 5;\n  assert.sameValue(x, 2);\n  x = 3;\n  await 6;\n  assert.sameValue(x, 4);\n  return x;\n}\nf().then(function(v) { assert.sameValue(v, 4); $DONE(); }, $DONE);\nassert.sameValue(x, 1);\nx = 2;\nPromise.resolve().then(function() { assert.sameValue(x, 3); x = 4; });"
theorem fifo_status : status fifo = some .complete := by kernel_rfl

private def registered := "var x = 0;\nasync function f() { await 1; return 9; }\nvar p = f();\np.then(function(v) { assert.sameValue(v, 9); x = 1; });\np.then(function() { assert.sameValue(x, 1); x = 2; });\np.then(function() { assert.sameValue(x, 2); $DONE(); });"
theorem registered_status : status registered = some .complete := by kernel_rfl

private def handled := "async function f() { try { return await Promise.reject(7); } finally { await 2; } }\nf().catch(function(e) { assert.sameValue(e, 7); $DONE(); });"
theorem handled_status : status handled = some .complete := by kernel_rfl

private def overridden := "async function f() { try { throw 1; } finally { return await Promise.resolve(3); } }\nf().then(function(v) { assert.sameValue(v, 3); $DONE(); }, $DONE);"
theorem overridden_status : status overridden = some .complete := by kernel_rfl

private def rejectionWins := "async function f() { try { return 7; } finally { await Promise.reject(8); } }\nf().catch(function(e) { assert.sameValue(e, 8); $DONE(); });"
theorem rejectionWins_status : status rejectionWins = some .complete := by kernel_rfl

private def handlerThrows := "Promise.resolve().then(function() { throw 11; }).catch(function(e) { assert.sameValue(e, 11); $DONE(); });"
theorem handlerThrows_status : status handlerThrows = some .complete := by kernel_rfl

private def onceOnly := "new Promise(function(resolve, reject) { resolve(3); reject(4); throw 5; }).then(function(v) { assert.sameValue(v, 3); $DONE(); }, $DONE);"
theorem onceOnly_status : status onceOnly = some .complete := by kernel_rfl

private def falseStatus := "Promise.reject(false).then($DONE, $DONE);"
theorem falseStatus_status : status falseStatus = some .complete := by kernel_rfl

private def zeroStatus := "$DONE(0);"
theorem zeroStatus_status : status zeroStatus = some .complete := by kernel_rfl

private def stringStatus := "$DONE(\"\");"
theorem stringStatus_status : status stringStatus = some .complete := by kernel_rfl

private def pendingElsewhere := "var unused = new Promise(function() {}); $DONE();"
theorem pendingElsewhere_status : status pendingElsewhere = some .complete := by kernel_rfl

private def delayed := "Promise.resolve().then($DONE);"
theorem delayed_status : status delayed = some .complete := by kernel_rfl

private def ordinary := "var x = 1;"
theorem ordinary_status : status ordinary = some .missing := by kernel_rfl
theorem ordinary_refutes {p : Program} (h : read ordinary = some p) : ¬ p.Passes :=
  status_refutes h ordinary_status (by intro e; cases e)

private def pending := "var p = new Promise(function() {}); async function f() { await p; $DONE(); } f();"
theorem pending_status : status pending = some .missing := by kernel_rfl
theorem pending_refutes {p : Program} (h : read pending = some p) : ¬ p.Passes :=
  status_refutes h pending_status (by intro e; cases e)

private def missingAfterReaction := "Promise.resolve(1).then(function(x) { assert.sameValue(x, 1); });"
theorem missingAfterReaction_status : status missingAfterReaction = some .missing := by kernel_rfl
theorem missingAfterReaction_refutes {p : Program} (h : read missingAfterReaction = some p) : ¬ p.Passes :=
  status_refutes h missingAfterReaction_status (by intro e; cases e)

private def doubleDone := "$DONE(); $DONE();"
theorem doubleDone_status : status doubleDone = some .duplicate := by kernel_rfl
theorem doubleDone_refutes {p : Program} (h : read doubleDone = some p) : ¬ p.Passes :=
  status_refutes h doubleDone_status (by intro e; cases e)

private def lateDone := "$DONE(); Promise.resolve().then($DONE);"
theorem lateDone_status : status lateDone = some .duplicate := by kernel_rfl
theorem lateDone_refutes {p : Program} (h : read lateDone = some p) : ¬ p.Passes :=
  status_refutes h lateDone_status (by intro e; cases e)

private def lateFailure := "$DONE(); Promise.reject(1).catch($DONE);"
theorem lateFailure_status : status lateFailure = some .duplicate := by kernel_rfl
theorem lateFailure_refutes {p : Program} (h : read lateFailure = some p) : ¬ p.Passes :=
  status_refutes h lateFailure_status (by intro e; cases e)

private def asyncFailure := "async function f() { await 0; throw 7; } f().catch($DONE);"
theorem asyncFailure_status : status asyncFailure = some .failure := by kernel_rfl
theorem asyncFailure_refutes {p : Program} (h : read asyncFailure = some p) : ¬ p.Passes :=
  status_refutes h asyncFailure_status (by intro e; cases e)

private def mainThrows := "$DONE(); throw 9;"
theorem mainThrows_status : status mainThrows = some .abrupt := by kernel_rfl
theorem mainThrows_refutes {p : Program} (h : read mainThrows = some p) : ¬ p.Passes :=
  status_refutes h mainThrows_status (by intro e; cases e)

private def notHandled := "$DONE(); Promise.reject(1);"
theorem notHandled_status : status notHandled = some .unhandled := by kernel_rfl
theorem notHandled_refutes {p : Program} (h : read notHandled = some p) : ¬ p.Passes :=
  status_refutes h notHandled_status (by intro e; cases e)

private def badValue := "Promise.resolve(42).then(function(v) { assert.sameValue(v, 0); }).then($DONE, $DONE);"
theorem badValue_status : status badValue = some .assertion := by kernel_rfl
theorem badValue_refutes {p : Program} (h : read badValue = some p) : ¬ p.Passes :=
  status_refutes h badValue_status (by intro e; cases e)

private def assertSuppressed := "async function f() { try { assert.sameValue(1, 2); } finally { return 0; } } f().then($DONE);"
theorem assertSuppressed_status : status assertSuppressed = some .assertion := by kernel_rfl
theorem assertSuppressed_refutes {p : Program} (h : read assertSuppressed = some p) : ¬ p.Passes :=
  status_refutes h assertSuppressed_status (by intro e; cases e)

private def asyncThrowNoDone := "async function f() { throw 4; } f();"
theorem asyncThrowNoDone_status : status asyncThrowNoDone = some .unhandled := by kernel_rfl
theorem asyncThrowNoDone_refutes {p : Program} (h : read asyncThrowNoDone = some p) : ¬ p.Passes :=
  status_refutes h asyncThrowNoDone_status (by intro e; cases e)

theorem fifo_trace : events fifo = some [
    .start 0, .pause 0 1, .check true, .resume 0 (fv 5), .check true, .pause 0 5,
    .link 4 unitResult, .check true, .resume 0 (fv 6), .check true,
    .link 2 (fv 4), .check true, .done undef] := by kernel_rfl

theorem missing_fuel : status delayed 0 = none := by kernel_rfl
theorem sufficient_fuel : status delayed 1 = some .complete := by kernel_rfl
theorem unfinished_duplicate : status lateDone 0 = none := by kernel_rfl
theorem budget_finds_duplicate : status lateDone 1 = some .duplicate := by kernel_rfl

-- Mere allocation of an unrelated pending promise need not prevent success.
-- A pending promise guarding the only report cannot make the host pass.
theorem wait_not_complete : (do
    let p ← read pending
    let (m,s) ← p.run 128
    let .pending _ ← s.promises.lookup 1 | none
    return (m,s.reports,s.promises.queue.length)) = some (Main.normal,[],0) := by kernel_rfl

-- Unsupported resolution with a promise is distinct from a rejected promise.
theorem no_unmodeled_adoption : status
    "var p = Promise.resolve(1); async function f() { return p; } f().then($DONE);"
      = none := by kernel_rfl

theorem rejects_shadowBuiltin : (read "var Promise = 1; $DONE();").isNone = true := by kernel_rfl

theorem rejects_shadowAssert : (read "var assert = 1; $DONE();").isNone = true := by kernel_rfl

theorem rejects_shadowDONE : (read "var $DONE = 0; $DONE();").isNone = true := by kernel_rfl

theorem rejects_shadowPrint : (read "var print = 1; $DONE();").isNone = true := by kernel_rfl

theorem rejects_shadowParam : (read "var x = 1; Promise.resolve().then(function(x) { $DONE(); });").isNone = true := by kernel_rfl

theorem rejects_shadowExecutor : (read "var x = 1; new Promise(function(x) { x(); }).then($DONE);").isNone = true := by kernel_rfl

theorem rejects_sameParam : (read "new Promise(function(r,r) { r(); }).then($DONE);").isNone = true := by kernel_rfl

theorem rejects_newlineThrow : (read "async function f() { throw\n7; } f().then($DONE);").isNone = true := by kernel_rfl

theorem rejects_newlineReturn : (read "async function f() { return\n1; } f().then($DONE);").isNone = true := by kernel_rfl

theorem rejects_newlineAsync : (read "async\nfunction f() {} f().then($DONE);").isNone = true := by kernel_rfl

theorem rejects_newlineArrow : (read "var f = async()\n=> {}; f().then($DONE);").isNone = true := by kernel_rfl

theorem rejects_notAsync : (read "Promise.resolve().then(function() { await 1; $DONE(); });").isNone = true := by kernel_rfl

theorem rejects_star : (read "async function* f() {} $DONE();").isNone = true := by kernel_rfl

theorem rejects_freeName : (read "async function f() { return unknown; } $DONE();").isNone = true := by kernel_rfl

theorem rejects_customThen : (read "var z = {then: function(v) {v(1);} }; Promise.resolve(z).then($DONE);").isNone = true := by kernel_rfl

theorem rejects_unknownEffect : (read "$DONE(); console.log(1);").isNone = true := by kernel_rfl

theorem rejects_tail : (read "$DONE(); }").isNone = true := by kernel_rfl

theorem rejects_unclosed : (read "Promise.resolve().then(function() { $DONE(); );").isNone = true := by kernel_rfl

theorem rejects_badApply : (read "$DONE(); Promise.resolve(1).finally(function(){});").isNone = true := by kernel_rfl

theorem rejects_postReport : (read "$DONE(); other();").isNone = true := by kernel_rfl

theorem rejects_badAwait : (read "async function f() { try { return 1; } finally { x = await 2; } } f().then($DONE);").isNone = true := by kernel_rfl

end JsProof.Test262.Async.Tests

#print axioms JsProof.Test262.Async.Value
#print axioms JsProof.Test262.Async.Value.truth
#print axioms JsProof.Test262.Async.Value.same
#print axioms JsProof.Test262.Async.Value.same_iff
#print axioms JsProof.Test262.Async.Outcome
#print axioms JsProof.Test262.Async.Outcome.supported
#print axioms JsProof.Test262.Async.Outcome.isRejection
#print axioms JsProof.Test262.Async.Promise
#print axioms JsProof.Test262.Async.Job
#print axioms JsProof.Test262.Async.State
#print axioms JsProof.Test262.Async.State.lookup
#print axioms JsProof.Test262.Async.State.put
#print axioms JsProof.Test262.Async.State.put_here
#print axioms JsProof.Test262.Async.State.put_other
#print axioms JsProof.Test262.Async.State.alloc
#print axioms JsProof.Test262.Async.State.allocated
#print axioms JsProof.Test262.Async.State.alloc_preserves
#print axioms JsProof.Test262.Async.State.subscribe
#print axioms JsProof.Test262.Async.jobs
#print axioms JsProof.Test262.Async.State.notify
#print axioms JsProof.Test262.Async.State.settle
#print axioms JsProof.Test262.Async.State.subscribe_pending
#print axioms JsProof.Test262.Async.State.subscribe_settled
#print axioms JsProof.Test262.Async.State.settle_pending
#print axioms JsProof.Test262.Async.State.settle_ignored
#print axioms JsProof.Test262.Async.State.settle_once
#print axioms JsProof.Test262.Async.State.notify_preserves
#print axioms JsProof.Test262.Async.State.fifo
#print axioms JsProof.Test262.Async.State.no_inline
#print axioms JsProof.Test262.Async.Expr
#print axioms JsProof.Test262.Async.Effect
#print axioms JsProof.Test262.Async.Executor
#print axioms JsProof.Test262.Async.Start
#print axioms JsProof.Test262.Async.Mode
#print axioms JsProof.Test262.Async.Instruction
#print axioms JsProof.Test262.Async.Body
#print axioms JsProof.Test262.Async.Handler
#print axioms JsProof.Test262.Async.Pair
#print axioms JsProof.Test262.Async.Head
#print axioms JsProof.Test262.Async.Statement
#print axioms JsProof.Test262.Async.Program
#print axioms JsProof.Test262.Async.undef
#print axioms JsProof.Test262.Async.unitResult
#print axioms JsProof.Test262.Async.Frame
#print axioms JsProof.Test262.Async.Reaction
#print axioms JsProof.Test262.Async.Event
#print axioms JsProof.Test262.Async.Runtime
#print axioms JsProof.Test262.Async.Runtime.push
#print axioms JsProof.Test262.Async.Runtime.bindVar
#print axioms JsProof.Test262.Async.Runtime.read
#print axioms JsProof.Test262.Async.Runtime.store
#print axioms JsProof.Test262.Async.Runtime.report
#print axioms JsProof.Test262.Async.Runtime.alloc
#print axioms JsProof.Test262.Async.Runtime.settle
#print axioms JsProof.Test262.Async.Runtime.subscribe
#print axioms JsProof.Test262.Async.outcome
#print axioms JsProof.Test262.Async.Runtime.eval
#print axioms JsProof.Test262.Async.Runtime.effect
#print axioms JsProof.Test262.Async.executor
#print axioms JsProof.Test262.Async.start
#print axioms JsProof.Test262.Async.Stop
#print axioms JsProof.Test262.Async.segment
#print axioms JsProof.Test262.Async.suspend
#print axioms JsProof.Test262.Async.finish
#print axioms JsProof.Test262.Async.complete
#print axioms JsProof.Test262.Async.execute
#print axioms JsProof.Test262.Async.enter
#print axioms JsProof.Test262.Async.resume
#print axioms JsProof.Test262.Async.handle
#print axioms JsProof.Test262.Async.runJob
#print axioms JsProof.Test262.Async.Runtime.dropHead
#print axioms JsProof.Test262.Async.step
#print axioms JsProof.Test262.Async.drain
#print axioms JsProof.Test262.Async.invoke
#print axioms JsProof.Test262.Async.chain
#print axioms JsProof.Test262.Async.Main
#print axioms JsProof.Test262.Async.scriptRun
#print axioms JsProof.Test262.Async.Program.run
#print axioms JsProof.Test262.Async.Quiesces
#print axioms JsProof.Test262.Async.step_fifo
#print axioms JsProof.Test262.Async.drain_idle
#print axioms JsProof.Test262.Async.drain_next
#print axioms JsProof.Test262.Async.drain_sound
#print axioms JsProof.Test262.Async.Quiesces.replay
#print axioms JsProof.Test262.Async.Quiesces.deterministic
#print axioms JsProof.Test262.Async.Quiesces.empty
#print axioms JsProof.Test262.Async.Verdict
#print axioms JsProof.Test262.Async.verdict
#print axioms JsProof.Test262.Async.Accepted
#print axioms JsProof.Test262.Async.verdict_iff
#print axioms JsProof.Test262.Async.Accepted.one_done
#print axioms JsProof.Test262.Async.Accepted.no_late_failure
#print axioms JsProof.Test262.Async.Executes
#print axioms JsProof.Test262.Async.Executes.deterministic
#print axioms JsProof.Test262.Async.Program.checkWithin
#print axioms JsProof.Test262.Async.Program.check
#print axioms JsProof.Test262.Async.Program.Passes
#print axioms JsProof.Test262.Async.Program.run_sound
#print axioms JsProof.Test262.Async.Program.checked
#print axioms JsProof.Test262.Async.Program.adequate
#print axioms JsProof.Test262.Async.Program.refute
#print axioms JsProof.Test262.Async.Tokens
#print axioms JsProof.Test262.Async.lexAll
#print axioms JsProof.Test262.Async.Reader
#print axioms JsProof.Test262.Async.Scope
#print axioms JsProof.Test262.Async.Scope.fresh
#print axioms JsProof.Test262.Async.terminator
#print axioms JsProof.Test262.Async.closes
#print axioms JsProof.Test262.Async.sameLine
#print axioms JsProof.Test262.Async.expr
#print axioms JsProof.Test262.Async.argument
#print axioms JsProof.Test262.Async.effect
#print axioms JsProof.Test262.Async.blockItems
#print axioms JsProof.Test262.Async.promise
#print axioms JsProof.Test262.Async.awaited
#print axioms JsProof.Test262.Async.instruction
#print axioms JsProof.Test262.Async.body
#print axioms JsProof.Test262.Async.handler
#print axioms JsProof.Test262.Async.links
#print axioms JsProof.Test262.Async.statement
#print axioms JsProof.Test262.Async.statements
#print axioms JsProof.Test262.Async.parse
#print axioms JsProof.Test262.Async.Pass
#print axioms JsProof.Test262.Async.pass
#print axioms JsProof.Test262.Async.segment_pause
#print axioms JsProof.Test262.Async.segment_done_before_pause
#print axioms JsProof.Test262.Async.await_settled
#print axioms JsProof.Test262.Async.await_pending
#print axioms JsProof.Test262.Async.await_scalar
#print axioms JsProof.Test262.Async.await_rejection
#print axioms JsProof.Test262.Async.finally_preserves
#print axioms JsProof.Test262.Async.finally_overrides
#print axioms JsProof.Test262.Async.finally_suspends
#print axioms JsProof.Test262.Async.no_handler_preserves
#print axioms JsProof.Test262.Async.done_observes_argument
#print axioms JsProof.Test262.Async.normal_without_done
#print axioms JsProof.Test262.Async.duplicate_not_accepted
#print axioms JsProof.Test262.Async.truthy_not_accepted
#print axioms JsProof.Test262.Async.Tests.status_refutes
#print axioms JsProof.Test262.Async.Tests.fifo_status
#print axioms JsProof.Test262.Async.Tests.registered_status
#print axioms JsProof.Test262.Async.Tests.handled_status
#print axioms JsProof.Test262.Async.Tests.overridden_status
#print axioms JsProof.Test262.Async.Tests.rejectionWins_status
#print axioms JsProof.Test262.Async.Tests.handlerThrows_status
#print axioms JsProof.Test262.Async.Tests.onceOnly_status
#print axioms JsProof.Test262.Async.Tests.falseStatus_status
#print axioms JsProof.Test262.Async.Tests.zeroStatus_status
#print axioms JsProof.Test262.Async.Tests.stringStatus_status
#print axioms JsProof.Test262.Async.Tests.pendingElsewhere_status
#print axioms JsProof.Test262.Async.Tests.delayed_status
#print axioms JsProof.Test262.Async.Tests.ordinary_status
#print axioms JsProof.Test262.Async.Tests.ordinary_refutes
#print axioms JsProof.Test262.Async.Tests.pending_status
#print axioms JsProof.Test262.Async.Tests.pending_refutes
#print axioms JsProof.Test262.Async.Tests.missingAfterReaction_status
#print axioms JsProof.Test262.Async.Tests.missingAfterReaction_refutes
#print axioms JsProof.Test262.Async.Tests.doubleDone_status
#print axioms JsProof.Test262.Async.Tests.doubleDone_refutes
#print axioms JsProof.Test262.Async.Tests.lateDone_status
#print axioms JsProof.Test262.Async.Tests.lateDone_refutes
#print axioms JsProof.Test262.Async.Tests.lateFailure_status
#print axioms JsProof.Test262.Async.Tests.lateFailure_refutes
#print axioms JsProof.Test262.Async.Tests.asyncFailure_status
#print axioms JsProof.Test262.Async.Tests.asyncFailure_refutes
#print axioms JsProof.Test262.Async.Tests.mainThrows_status
#print axioms JsProof.Test262.Async.Tests.mainThrows_refutes
#print axioms JsProof.Test262.Async.Tests.notHandled_status
#print axioms JsProof.Test262.Async.Tests.notHandled_refutes
#print axioms JsProof.Test262.Async.Tests.badValue_status
#print axioms JsProof.Test262.Async.Tests.badValue_refutes
#print axioms JsProof.Test262.Async.Tests.assertSuppressed_status
#print axioms JsProof.Test262.Async.Tests.assertSuppressed_refutes
#print axioms JsProof.Test262.Async.Tests.asyncThrowNoDone_status
#print axioms JsProof.Test262.Async.Tests.asyncThrowNoDone_refutes
#print axioms JsProof.Test262.Async.Tests.fifo_trace
#print axioms JsProof.Test262.Async.Tests.missing_fuel
#print axioms JsProof.Test262.Async.Tests.sufficient_fuel
#print axioms JsProof.Test262.Async.Tests.unfinished_duplicate
#print axioms JsProof.Test262.Async.Tests.budget_finds_duplicate
#print axioms JsProof.Test262.Async.Tests.wait_not_complete
#print axioms JsProof.Test262.Async.Tests.no_unmodeled_adoption
#print axioms JsProof.Test262.Async.Tests.rejects_shadowBuiltin
#print axioms JsProof.Test262.Async.Tests.rejects_shadowAssert
#print axioms JsProof.Test262.Async.Tests.rejects_shadowDONE
#print axioms JsProof.Test262.Async.Tests.rejects_shadowPrint
#print axioms JsProof.Test262.Async.Tests.rejects_shadowParam
#print axioms JsProof.Test262.Async.Tests.rejects_shadowExecutor
#print axioms JsProof.Test262.Async.Tests.rejects_sameParam
#print axioms JsProof.Test262.Async.Tests.rejects_newlineThrow
#print axioms JsProof.Test262.Async.Tests.rejects_newlineReturn
#print axioms JsProof.Test262.Async.Tests.rejects_newlineAsync
#print axioms JsProof.Test262.Async.Tests.rejects_newlineArrow
#print axioms JsProof.Test262.Async.Tests.rejects_notAsync
#print axioms JsProof.Test262.Async.Tests.rejects_star
#print axioms JsProof.Test262.Async.Tests.rejects_freeName
#print axioms JsProof.Test262.Async.Tests.rejects_customThen
#print axioms JsProof.Test262.Async.Tests.rejects_unknownEffect
#print axioms JsProof.Test262.Async.Tests.rejects_tail
#print axioms JsProof.Test262.Async.Tests.rejects_unclosed
#print axioms JsProof.Test262.Async.Tests.rejects_badApply
#print axioms JsProof.Test262.Async.Tests.rejects_postReport
#print axioms JsProof.Test262.Async.Tests.rejects_badAwait
