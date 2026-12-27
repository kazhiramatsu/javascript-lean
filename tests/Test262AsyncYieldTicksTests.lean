import Test262AsyncYieldTicks
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AsyncYieldTicks.Tests


def acceptsText (body : String) : Bool :=
  match lexAll body with
  | .ok ts =>
    match parse ts with
    | some p => check p
    | none => false
  | _ => false

def helper (expected gap : String) :=
  "var expected=[" ++ expected ++ "];var actual=[];" ++
  "var asyncIter={[Symbol.asyncIterator](){return this;},next(){return {done:false,};}," ++
  "get return(){actual.push('get return');}};" ++
  "async function*f(){actual.push('start');yield" ++ gap ++
  "*asyncIter;actual.push('stop - never reached');}" ++
  "Promise.resolve(0).then(()=>actual.push('tick 1')).then(()=>actual.push('tick 2'))" ++
  ".then(()=>actual.push('tick 3')).then(()=>{assert.compareArray(actual,expected," ++
  "'Ticks for return with thenable getter');}).then($DONE,$DONE);" ++
  "var it=f();it.next();it.return({get then(){actual.push('get then');}});"

def early := "'start','tick 1','get then','tick 2','get return',"

theorem twice : acceptsText (helper (early ++ "'get then','tick 3'") "/* ok */") =
    true := by kernel_rfl
theorem missingSecondRead : acceptsText (helper (early ++ "'tick 3'") "") =
    false := by kernel_rfl
theorem restricted : acceptsText (helper (early ++ "'get then','tick 3'") "/*\n*/") =
    false := by kernel_rfl

theorem wrongArray : acceptsText (helper "'start','tick 1'" "") = false := by kernel_rfl

theorem noHole : acceptsText (helper (early ++ ",'get then','tick 3'") "") =
    false := by kernel_rfl

theorem noExtra : acceptsText (helper (early ++ "'get then','tick 3'") "" ++ "$DONE();") =
    false := by kernel_rfl

theorem allAccepted (f : Form) :
    check ⟨f,(labels f).map Tag.text⟩ = true :=
  check_iff.mpr ((passes_iff _).mpr rfl)

theorem delegatedDelay :
    labels .delegated =
      [.start,.tick1,.getThen,.tick2,.getReturn,.getThen,.tick3] ∧
    budget .delegated = 8 := ⟨rfl,rfl⟩

theorem queuedReturn :
    labels .plain = [.start,.tick1,.getThen,.tick2] ∧ budget .plain = 6 := ⟨rfl,rfl⟩

theorem delayedExpressions :
    labels .endings = [.tick1,.g1,.g2,.tick2,.g3,.g4] ∧ budget .endings = 10 := ⟨rfl,rfl⟩

theorem handledFailure :
    ((driver ⟨.plain,[]⟩).run 6).map (fun s => (s.data.done,s.tasks.unhandled)) =
      some ([Async.Value.testError 0],[]) := by kernel_rfl


end JsProof.Test262.AsyncYieldTicks.Tests

#print axioms JsProof.Test262.AsyncYieldTicks.Tag
#print axioms JsProof.Test262.AsyncYieldTicks.Tag.text
#print axioms JsProof.Test262.AsyncYieldTicks.Form
#print axioms JsProof.Test262.AsyncYieldTicks.Program
#print axioms JsProof.Test262.AsyncYieldTicks.Store
#print axioms JsProof.Test262.AsyncYieldTicks.specimen
#print axioms JsProof.Test262.AsyncYieldTicks.emit
#print axioms JsProof.Test262.AsyncYieldTicks.call
#print axioms JsProof.Test262.AsyncYieldTicks.read
#print axioms JsProof.Test262.AsyncYieldTicks.prepare
#print axioms JsProof.Test262.AsyncYieldTicks.innerValue
#print axioms JsProof.Test262.AsyncYieldTicks.missingReturn
#print axioms JsProof.Test262.AsyncYieldTicks.noCall
#print axioms JsProof.Test262.AsyncYieldTicks.firstLookup
#print axioms JsProof.Test262.AsyncYieldTicks.returnLookup
#print axioms JsProof.Test262.AsyncYieldTicks.delegatedEffects
#print axioms JsProof.Test262.AsyncYieldTicks.wrongReceiver
#print axioms JsProof.Test262.AsyncYieldTicks.undef
#print axioms JsProof.Test262.AsyncYieldTicks.num
#print axioms JsProof.Test262.AsyncYieldTicks.Ending
#print axioms JsProof.Test262.AsyncYieldTicks.Ending.expression
#print axioms JsProof.Test262.AsyncYieldTicks.Await
#print axioms JsProof.Test262.AsyncYieldTicks.Task
#print axioms JsProof.Test262.AsyncYieldTicks.Reply
#print axioms JsProof.Test262.AsyncYieldTicks.Pending
#print axioms JsProof.Test262.AsyncYieldTicks.State
#print axioms JsProof.Test262.AsyncYieldTicks.Job
#print axioms JsProof.Test262.AsyncYieldTicks.Ops
#print axioms JsProof.Test262.AsyncYieldTicks.Batch
#print axioms JsProof.Test262.AsyncYieldTicks.Driver
#print axioms JsProof.Test262.AsyncYieldTicks.World
#print axioms JsProof.Test262.AsyncYieldTicks.complete
#print axioms JsProof.Test262.AsyncYieldTicks.packet
#print axioms JsProof.Test262.AsyncYieldTicks.settle
#print axioms JsProof.Test262.AsyncYieldTicks.suspend
#print axioms JsProof.Test262.AsyncYieldTicks.timer
#print axioms JsProof.Test262.AsyncYieldTicks.ending
#print axioms JsProof.Test262.AsyncYieldTicks.four
#print axioms JsProof.Test262.AsyncYieldTicks.operand
#print axioms JsProof.Test262.AsyncYieldTicks.interrupt
#print axioms JsProof.Test262.AsyncYieldTicks.initial
#print axioms JsProof.Test262.AsyncYieldTicks.launch
#print axioms JsProof.Test262.AsyncYieldTicks.bare_step
#print axioms JsProof.Test262.AsyncYieldTicks.explicit_step
#print axioms JsProof.Test262.AsyncYieldTicks.before_tick
#print axioms JsProof.Test262.AsyncYieldTicks.respond
#print axioms JsProof.Test262.AsyncYieldTicks.firstValue
#print axioms JsProof.Test262.AsyncYieldTicks.yieldStep
#print axioms JsProof.Test262.AsyncYieldTicks.returning
#print axioms JsProof.Test262.AsyncYieldTicks.resume
#print axioms JsProof.Test262.AsyncYieldTicks.push
#print axioms JsProof.Test262.AsyncYieldTicks.assertion
#print axioms JsProof.Test262.AsyncYieldTicks.notify
#print axioms JsProof.Test262.AsyncYieldTicks.dispatch
#print axioms JsProof.Test262.AsyncYieldTicks.handle
#print axioms JsProof.Test262.AsyncYieldTicks.accepts
#print axioms JsProof.Test262.AsyncYieldTicks.driver
#print axioms JsProof.Test262.AsyncYieldTicks.Executed
#print axioms JsProof.Test262.AsyncYieldTicks.return_plain
#print axioms JsProof.Test262.AsyncYieldTicks.return_delegated
#print axioms JsProof.Test262.AsyncYieldTicks.labels
#print axioms JsProof.Test262.AsyncYieldTicks.beforePath
#print axioms JsProof.Test262.AsyncYieldTicks.slot
#print axioms JsProof.Test262.AsyncYieldTicks.history
#print axioms JsProof.Test262.AsyncYieldTicks.budget
#print axioms JsProof.Test262.AsyncYieldTicks.replies
#print axioms JsProof.Test262.AsyncYieldTicks.operandLength
#print axioms JsProof.Test262.AsyncYieldTicks.compareJob
#print axioms JsProof.Test262.AsyncYieldTicks.walk
#print axioms JsProof.Test262.AsyncYieldTicks.checkpoint
#print axioms JsProof.Test262.AsyncYieldTicks.walk_run
#print axioms JsProof.Test262.AsyncYieldTicks.walk_to
#print axioms JsProof.Test262.AsyncYieldTicks.independent
#print axioms JsProof.Test262.AsyncYieldTicks.before_comparison
#print axioms JsProof.Test262.AsyncYieldTicks.verdict
#print axioms JsProof.Test262.AsyncYieldTicks.compareResult
#print axioms JsProof.Test262.AsyncYieldTicks.compare_step
#print axioms JsProof.Test262.AsyncYieldTicks.suffixRun
#print axioms JsProof.Test262.AsyncYieldTicks.run_exact
#print axioms JsProof.Test262.AsyncYieldTicks.finalData
#print axioms JsProof.Test262.AsyncYieldTicks.outcome
#print axioms JsProof.Test262.AsyncYieldTicks.Summary
#print axioms JsProof.Test262.AsyncYieldTicks.good
#print axioms JsProof.Test262.AsyncYieldTicks.bad
#print axioms JsProof.Test262.AsyncYieldTicks.summary
#print axioms JsProof.Test262.AsyncYieldTicks.Runs
#print axioms JsProof.Test262.AsyncYieldTicks.starts_empty
#print axioms JsProof.Test262.AsyncYieldTicks.step_event
#print axioms JsProof.Test262.AsyncYieldTicks.trail
#print axioms JsProof.Test262.AsyncYieldTicks.cost
#print axioms JsProof.Test262.AsyncYieldTicks.total
#print axioms JsProof.Test262.AsyncYieldTicks.accepted_iff
#print axioms JsProof.Test262.AsyncYieldTicks.passes_iff
#print axioms JsProof.Test262.AsyncYieldTicks.check
#print axioms JsProof.Test262.AsyncYieldTicks.check_iff
#print axioms JsProof.Test262.AsyncYieldTicks.execution
#print axioms JsProof.Test262.AsyncYieldTicks.Tokens
#print axioms JsProof.Test262.AsyncYieldTicks.lexAll
#print axioms JsProof.Test262.AsyncYieldTicks.array
#print axioms JsProof.Test262.AsyncYieldTicks.arrays
#print axioms JsProof.Test262.AsyncYieldTicks.pushTokens
#print axioms JsProof.Test262.AsyncYieldTicks.beginGenerator
#print axioms JsProof.Test262.AsyncYieldTicks.timerStep
#print axioms JsProof.Test262.AsyncYieldTicks.timerChain
#print axioms JsProof.Test262.AsyncYieldTicks.request
#print axioms JsProof.Test262.AsyncYieldTicks.endings
#print axioms JsProof.Test262.AsyncYieldTicks.iterator
#print axioms JsProof.Test262.AsyncYieldTicks.interrupted
#print axioms JsProof.Test262.AsyncYieldTicks.parse
#print axioms JsProof.Test262.AsyncYieldTicks.Pass
#print axioms JsProof.Test262.AsyncYieldTicks.pass
#print axioms JsProof.Test262.AsyncYieldTicks.Pass.replay
#print axioms JsProof.Test262.AsyncYieldTicks.Pass.fifo
#print axioms JsProof.Test262.AsyncYieldTicks.order_iff
#print axioms JsProof.Test262.AsyncYieldTicks.Tests.twice
#print axioms JsProof.Test262.AsyncYieldTicks.Tests.missingSecondRead
#print axioms JsProof.Test262.AsyncYieldTicks.Tests.restricted
#print axioms JsProof.Test262.AsyncYieldTicks.Tests.wrongArray
#print axioms JsProof.Test262.AsyncYieldTicks.Tests.noHole
#print axioms JsProof.Test262.AsyncYieldTicks.Tests.noExtra
#print axioms JsProof.Test262.AsyncYieldTicks.Tests.allAccepted
#print axioms JsProof.Test262.AsyncYieldTicks.Tests.delegatedDelay
#print axioms JsProof.Test262.AsyncYieldTicks.Tests.queuedReturn
#print axioms JsProof.Test262.AsyncYieldTicks.Tests.delayedExpressions
#print axioms JsProof.Test262.AsyncYieldTicks.Tests.handledFailure
