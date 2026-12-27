import Test262AsyncForbidden
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 6000000

namespace JsProof.Test262.AsyncForbidden.Tests

private def read (s : String) : Option Program := do
  let .ok tokens := lexAll s | none
  parse tokens

private def accepts (s : String) := (read s).any Program.check

private def endCall (expected : String := "5") :=
  ".then(()=>{assert.sameValue(count," ++ expected ++ ",'checked');},$DONE).then($DONE,$DONE);"
private def count := "var count=4;"
private def testOwn := "assert.sameValue(task.hasOwnProperty('arguments'),false);count++;"
private def named := count ++ "var task=async function task(){" ++ testOwn ++ "}\ntask()" ++ endCall
private def pre := "var tag=Symbol();function inspect(){return inspect.hasOwnProperty('caller')?inspect.caller:tag;}"
private def first := "let desc=Object.getOwnPropertyDescriptor(inspect,'caller');"
private def change := "if(desc&&desc.configurable&&true){Object.defineProperty(inspect,'caller',{get(){return 8}});}"
private def checked (expected : String := "8") := "var actual=inspect();if(desc&&desc.configurable&&true){assert.sameValue(actual," ++ expected ++ ");}"
private def compareActive := "if(actual!==tag){assert.notSameValue(actual,this.run);}count++;"
private def cls (expected : String := "8") := pre ++ count ++ "class Job{async *run(){" ++ first ++ change ++
  checked expected ++ compareActive ++ "}}Job.prototype.run().next()" ++ endCall

theorem namedTest : accepts named = true := by kernel_rfl
theorem methodTest : accepts cls = true := by kernel_rfl
theorem wrongEdit : accepts (cls "9") = false := by kernel_rfl
private def arrow (afterAsync beforeArrow : String) :=
  count ++ "var task;task=async" ++ afterAsync ++ "()" ++ beforeArrow ++ "=>{" ++
  testOwn ++ "};task()" ++ endCall
private def methodStart := count ++ "var A=class{static async *go(){"
private def methodBody := "assert.sameValue(this.go.hasOwnProperty('caller'),false);count++;}};"
private def methodCall := "A.go().next()"
private def freeStart := count ++ "var task=async function"
private def freeEnd := "{" ++ testOwn ++ "};task()" ++ endCall

theorem arrowTest : accepts (arrow " " "") = true := by kernel_rfl
theorem separatedAsync : read (arrow "/*\n*/" "") = none := by kernel_rfl
theorem arrowLine : read (arrow " " "\n") = none := by kernel_rfl
theorem staticMethod : accepts (methodStart ++ methodBody ++ methodCall ++ endCall) = true :=
  by kernel_rfl
theorem wrongOwner : read (methodStart ++ methodBody ++ "A.prototype.go().next()" ++ endCall) = none :=
  by kernel_rfl
theorem wrongPull : read (methodStart ++ methodBody ++ "A.go()" ++ endCall) = none := by kernel_rfl
theorem wrongCount : accepts (methodStart ++ methodBody ++ methodCall ++ endCall "6") = false :=
  by kernel_rfl
theorem extraSource : read (named ++ "$DONE();") = none := by kernel_rfl
theorem capture : read (freeStart ++ " count()" ++ freeEnd) = none := by kernel_rfl
theorem shadowsAssertion : read (freeStart ++ " assert()" ++ freeEnd) = none := by kernel_rfl
theorem wrongBinding : read (freeStart ++ "(){assert.sameValue(task.hasOwnProperty('caller'),false);count++;};other()" ++ endCall) =
    none := by kernel_rfl
theorem missingAsi : read (freeStart ++ "(){" ++ testOwn ++ "}task()" ++ endCall) = none :=
  by kernel_rfl
theorem helperNeedsStrict : read (pre ++ count ++ "var obj={async run(){" ++ first ++ change ++
    checked ++ compareActive ++ "}};obj.run()" ++ endCall) = none := by kernel_rfl
theorem escapedDirective : read (pre ++ count ++ "var obj={async run(){'use\\x20strict';" ++ first ++
    change ++ checked ++ compareActive ++ "}};obj.run()" ++ endCall) = none := by kernel_rfl
theorem explicitDirective : accepts (pre ++ count ++ "var obj={async run(){'use strict';" ++ first ++
    change ++ checked ++ compareActive ++ "}};obj.run()" ++ endCall) = true := by kernel_rfl

theorem noDuplicateSuccess :
    (closed true false true).reports = [.testError 0,Async.undef] := by kernel_rfl
theorem mismatchCounter : (closed false true false).reports = [.testError 1] := by kernel_rfl
theorem underBudget : (machine true).run (opened true true) 1 = none := by kernel_rfl
theorem done : (closed true true true).reports = [Async.undef] := by kernel_rfl
theorem twoJobs (g ok same : Bool) : ∃ s, (machine same).run (opened g ok) 2 = some s :=
  (budget ..).mpr (Nat.le_refl _)
theorem noSecondResume (n : Nat) : activate true ⟨.completed,n⟩ = none := rfl

end JsProof.Test262.AsyncForbidden.Tests

#print axioms JsProof.Test262.AsyncForbidden.text
#print axioms JsProof.Test262.AsyncForbidden.property
#print axioms JsProof.Test262.AsyncForbidden.poison
#print axioms JsProof.Test262.AsyncForbidden.functionPrototype
#print axioms JsProof.Test262.AsyncForbidden.active
#print axioms JsProof.Test262.AsyncForbidden.Log
#print axioms JsProof.Test262.AsyncForbidden.realm
#print axioms JsProof.Test262.AsyncForbidden.invoke
#print axioms JsProof.Test262.AsyncForbidden.own
#print axioms JsProof.Test262.AsyncForbidden.missing
#print axioms JsProof.Test262.AsyncForbidden.absent
#print axioms JsProof.Test262.AsyncForbidden.inherited
#print axioms JsProof.Test262.AsyncForbidden.Observation
#print axioms JsProof.Test262.AsyncForbidden.observe
#print axioms JsProof.Test262.AsyncForbidden.Observation.good
#print axioms JsProof.Test262.AsyncForbidden.Observation.ok
#print axioms JsProof.Test262.AsyncForbidden.Observation.ok_iff
#print axioms JsProof.Test262.AsyncForbidden.Tokens
#print axioms JsProof.Test262.AsyncForbidden.lexAll
#print axioms JsProof.Test262.AsyncForbidden.Form
#print axioms JsProof.Test262.AsyncForbidden.Target
#print axioms JsProof.Test262.AsyncForbidden.Target.outer
#print axioms JsProof.Test262.AsyncForbidden.Target.display
#print axioms JsProof.Test262.AsyncForbidden.Target.generator
#print axioms JsProof.Test262.AsyncForbidden.Target.receiver
#print axioms JsProof.Test262.AsyncForbidden.Target.strict
#print axioms JsProof.Test262.AsyncForbidden.Target.shape
#print axioms JsProof.Test262.AsyncForbidden.Invocation
#print axioms JsProof.Test262.AsyncForbidden.Program
#print axioms JsProof.Test262.AsyncForbidden.Program.scoped
#print axioms JsProof.Test262.AsyncForbidden.Program.enters
#print axioms JsProof.Test262.AsyncForbidden.Program.safe
#print axioms JsProof.Test262.AsyncForbidden.Program.check
#print axioms JsProof.Test262.AsyncForbidden.Program.observation
#print axioms JsProof.Test262.AsyncForbidden.Program.Allowed
#print axioms JsProof.Test262.AsyncForbidden.Verified
#print axioms JsProof.Test262.AsyncForbidden.indirect_strict
#print axioms JsProof.Test262.AsyncForbidden.verified
#print axioms JsProof.Test262.AsyncForbidden.Verified.detect
#print axioms JsProof.Test262.AsyncForbidden.uniform_iff
#print axioms JsProof.Test262.AsyncForbidden.Verified.number
#print axioms JsProof.Test262.AsyncForbidden.directive
#print axioms JsProof.Test262.AsyncForbidden.asyncHead
#print axioms JsProof.Test262.AsyncForbidden.methodHead
#print axioms JsProof.Test262.AsyncForbidden.freeHead
#print axioms JsProof.Test262.AsyncForbidden.heading
#print axioms JsProof.Test262.AsyncForbidden.body
#print axioms JsProof.Test262.AsyncForbidden.terminate
#print axioms JsProof.Test262.AsyncForbidden.endDefinition
#print axioms JsProof.Test262.AsyncForbidden.callee
#print axioms JsProof.Test262.AsyncForbidden.invocation
#print axioms JsProof.Test262.AsyncForbidden.callback
#print axioms JsProof.Test262.AsyncForbidden.source
#print axioms JsProof.Test262.AsyncForbidden.parse
#print axioms JsProof.Test262.AsyncForbidden.parsed
#print axioms JsProof.Test262.AsyncForbidden.Tag
#print axioms JsProof.Test262.AsyncForbidden.Tasks
#print axioms JsProof.Test262.AsyncForbidden.Job
#print axioms JsProof.Test262.AsyncForbidden.response
#print axioms JsProof.Test262.AsyncForbidden.scheduled
#print axioms JsProof.Test262.AsyncForbidden.World
#print axioms JsProof.Test262.AsyncForbidden.World.observed
#print axioms JsProof.Test262.AsyncForbidden.World.settle
#print axioms JsProof.Test262.AsyncForbidden.World.done
#print axioms JsProof.Test262.AsyncForbidden.nextResult
#print axioms JsProof.Test262.AsyncForbidden.handle
#print axioms JsProof.Test262.AsyncForbidden.pop
#print axioms JsProof.Test262.AsyncForbidden.machine
#print axioms JsProof.Test262.AsyncForbidden.opened
#print axioms JsProof.Test262.AsyncForbidden.continuation
#print axioms JsProof.Test262.AsyncForbidden.history
#print axioms JsProof.Test262.AsyncForbidden.interim
#print axioms JsProof.Test262.AsyncForbidden.closed
#print axioms JsProof.Test262.AsyncForbidden.notifications
#print axioms JsProof.Test262.AsyncForbidden.registration
#print axioms JsProof.Test262.AsyncForbidden.step_one
#print axioms JsProof.Test262.AsyncForbidden.step_two
#print axioms JsProof.Test262.AsyncForbidden.reactions
#print axioms JsProof.Test262.AsyncForbidden.budget
#print axioms JsProof.Test262.AsyncForbidden.accepted
#print axioms JsProof.Test262.AsyncForbidden.Phase
#print axioms JsProof.Test262.AsyncForbidden.Frame
#print axioms JsProof.Test262.AsyncForbidden.Program.callFrame
#print axioms JsProof.Test262.AsyncForbidden.activate
#print axioms JsProof.Test262.AsyncForbidden.Program.bodyOK
#print axioms JsProof.Test262.AsyncForbidden.Program.after
#print axioms JsProof.Test262.AsyncForbidden.compare
#print axioms JsProof.Test262.AsyncForbidden.Program.compared
#print axioms JsProof.Test262.AsyncForbidden.Program.launch
#print axioms JsProof.Test262.AsyncForbidden.Program.run
#print axioms JsProof.Test262.AsyncForbidden.Program.done
#print axioms JsProof.Test262.AsyncForbidden.Safe
#print axioms JsProof.Test262.AsyncForbidden.safe
#print axioms JsProof.Test262.AsyncForbidden.Verified.safe
#print axioms JsProof.Test262.AsyncForbidden.Safe.entry
#print axioms JsProof.Test262.AsyncForbidden.Safe.launched
#print axioms JsProof.Test262.AsyncForbidden.Safe.executed
#print axioms JsProof.Test262.AsyncForbidden.comparison_iff
#print axioms JsProof.Test262.AsyncForbidden.Safe.accepted_iff
#print axioms JsProof.Test262.AsyncForbidden.Safe.run_iff
#print axioms JsProof.Test262.AsyncForbidden.Safe.method
#print axioms JsProof.Test262.AsyncForbidden.Finished
#print axioms JsProof.Test262.AsyncForbidden.Verified.finished
#print axioms JsProof.Test262.AsyncForbidden.Program.Success
#print axioms JsProof.Test262.AsyncForbidden.Program.success
#print axioms JsProof.Test262.AsyncForbidden.robust
#print axioms JsProof.Test262.AsyncForbidden.Safe.refuted
#print axioms JsProof.Test262.AsyncForbidden.Check
#print axioms JsProof.Test262.AsyncForbidden.Check.passed
#print axioms JsProof.Test262.AsyncForbidden.Observation.events
#print axioms JsProof.Test262.AsyncForbidden.Program.events
#print axioms JsProof.Test262.AsyncForbidden.Observation.checked
#print axioms JsProof.Test262.AsyncForbidden.Finished.all_passed
#print axioms JsProof.Test262.AsyncForbidden.direct_events
#print axioms JsProof.Test262.AsyncForbidden.absent_events
#print axioms JsProof.Test262.AsyncForbidden.retained_events
#print axioms JsProof.Test262.AsyncForbidden.edited_events
#print axioms JsProof.Test262.AsyncForbidden.Pass
#print axioms JsProof.Test262.AsyncForbidden.pass
#print axioms JsProof.Test262.AsyncForbidden.Diagnostic
#print axioms JsProof.Test262.AsyncForbidden.refuted
#print axioms JsProof.Test262.AsyncForbidden.Tests.namedTest
#print axioms JsProof.Test262.AsyncForbidden.Tests.methodTest
#print axioms JsProof.Test262.AsyncForbidden.Tests.wrongEdit
#print axioms JsProof.Test262.AsyncForbidden.Tests.arrowTest
#print axioms JsProof.Test262.AsyncForbidden.Tests.separatedAsync
#print axioms JsProof.Test262.AsyncForbidden.Tests.arrowLine
#print axioms JsProof.Test262.AsyncForbidden.Tests.staticMethod
#print axioms JsProof.Test262.AsyncForbidden.Tests.wrongOwner
#print axioms JsProof.Test262.AsyncForbidden.Tests.wrongPull
#print axioms JsProof.Test262.AsyncForbidden.Tests.wrongCount
#print axioms JsProof.Test262.AsyncForbidden.Tests.extraSource
#print axioms JsProof.Test262.AsyncForbidden.Tests.capture
#print axioms JsProof.Test262.AsyncForbidden.Tests.shadowsAssertion
#print axioms JsProof.Test262.AsyncForbidden.Tests.wrongBinding
#print axioms JsProof.Test262.AsyncForbidden.Tests.missingAsi
#print axioms JsProof.Test262.AsyncForbidden.Tests.helperNeedsStrict
#print axioms JsProof.Test262.AsyncForbidden.Tests.escapedDirective
#print axioms JsProof.Test262.AsyncForbidden.Tests.explicitDirective
#print axioms JsProof.Test262.AsyncForbidden.Tests.noDuplicateSuccess
#print axioms JsProof.Test262.AsyncForbidden.Tests.mismatchCounter
#print axioms JsProof.Test262.AsyncForbidden.Tests.underBudget
#print axioms JsProof.Test262.AsyncForbidden.Tests.done
#print axioms JsProof.Test262.AsyncForbidden.Tests.twoJobs
#print axioms JsProof.Test262.AsyncForbidden.Tests.noSecondResume
