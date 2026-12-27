import Test262DynamicCycle
import Test262Reflexivity
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 5500000

namespace JsProof.Test262.DynamicCycle.Tests

private def header := "asyncTest(async function(){var u=null;try{await import('./d.js');}"
private def inspectU := "assert.notSameValue(u,null);assert.sameValue(u instanceof Error,true);assert.sameValue(u.message,'bad');"
private def one := header ++ "catch(e){u=e;}" ++ inspectU
private def two := "var v=null;try{await import('./c.js');}catch(e){v=e;}assert.notSameValue(v,null);"
private def last := "assert.sameValue(v,u);});"
private def script := one ++ two ++ last
private def fail := "throw new Error('bad');"
private def backEdge := "import './b.js';"
private def graph (src edge error : String) : List Modules.File := [
  ⟨"./app.js",src⟩,⟨"./d.js","import './b.js';import './x.js';"⟩,
  ⟨"./b.js","import './c.js';await Promise.resolve(0);" ++ error⟩,
  ⟨"./c.js","import './a.js';await Promise.resolve(0);"⟩,
  ⟨"./a.js",edge ++ "await Promise.resolve(0);"⟩,
  ⟨"./x.js","import './a.js';await Promise.resolve(0);"⟩]

theorem positive : ∀ strict, Pass strict (graph script backEdge fail) := sound (by kernel_rfl)
theorem wrong_back_edge : check (graph script "import './c.js';" fail) = false := by kernel_rfl
theorem wrong_message : check (graph script backEdge
    "throw new Error('other');") = false := by kernel_rfl

theorem restricted_throw : check (graph script backEdge
    "throw\nnew Error('bad');") = false := by kernel_rfl

theorem binding : check (graph (header ++ "catch(u){u=u;}" ++ inspectU ++ two ++ last)
    backEdge fail) = false := by kernel_rfl

theorem missing_identity : check (graph (one ++ two ++ "});") backEdge fail) = false := by kernel_rfl

theorem wrong_identity : check (graph (one ++ two ++ "assert.sameValue(v,v);});")
    backEdge fail) = false := by kernel_rfl

theorem side_effect : check (graph script backEdge (fail ++ "sideEffect();")) = false := by kernel_rfl

theorem same_message_isnt_identity :
    finalChecks (.object 11) (.object 12) = false := by kernel_rfl

theorem initial_failure : ∃ t, evaluateRoot (added 17) .c = some (9,t) ∧
    t.tasks.lookup 9 = some (.settled ModuleDynamic.returned) ∧
    (replayed 17).tasks.lookup 9 ≠ t.tasks.lookup 9 := bypass 17

theorem synchronous_failure :
    let s : State := (caught 17).put .b {status := .done, failure := some 17}
    evaluate .es2025 s .b = none ∧ evaluate .draft s .b = evaluateRoot s .b := by
  intro s
  exact no_root (reason := 17) rfl rfl rfl


end JsProof.Test262.DynamicCycle.Tests

#print axioms JsProof.Test262.DynamicCycle.Vertex
#print axioms JsProof.Test262.DynamicCycle.Table
#print axioms JsProof.Test262.DynamicCycle.Table.fill
#print axioms JsProof.Test262.DynamicCycle.Table.get
#print axioms JsProof.Test262.DynamicCycle.Table.set
#print axioms JsProof.Test262.DynamicCycle.Table.here
#print axioms JsProof.Test262.DynamicCycle.Table.other
#print axioms JsProof.Test262.DynamicCycle.Action
#print axioms JsProof.Test262.DynamicCycle.Module
#print axioms JsProof.Test262.DynamicCycle.Plan
#print axioms JsProof.Test262.DynamicCycle.plan
#print axioms JsProof.Test262.DynamicCycle.Status
#print axioms JsProof.Test262.DynamicCycle.Cell
#print axioms JsProof.Test262.DynamicCycle.Job
#print axioms JsProof.Test262.DynamicCycle.Tasks
#print axioms JsProof.Test262.DynamicCycle.State
#print axioms JsProof.Test262.DynamicCycle.State.cell
#print axioms JsProof.Test262.DynamicCycle.State.put
#print axioms JsProof.Test262.DynamicCycle.rejected
#print axioms JsProof.Test262.DynamicCycle.zero
#print axioms JsProof.Test262.DynamicCycle.launch
#print axioms JsProof.Test262.DynamicCycle.action
#print axioms JsProof.Test262.DynamicCycle.beginVisit
#print axioms JsProof.Test262.DynamicCycle.dependency
#print axioms JsProof.Test262.DynamicCycle.close
#print axioms JsProof.Test262.DynamicCycle.finishVisit
#print axioms JsProof.Test262.DynamicCycle.visit
#print axioms JsProof.Test262.DynamicCycle.on_stack
#print axioms JsProof.Test262.DynamicCycle.redirected
#print axioms JsProof.Test262.DynamicCycle.boot
#print axioms JsProof.Test262.DynamicCycle.first
#print axioms JsProof.Test262.DynamicCycle.discovered
#print axioms JsProof.Test262.DynamicCycle.Traversed
#print axioms JsProof.Test262.DynamicCycle.traversed
#print axioms JsProof.Test262.DynamicCycle.notifyRoot
#print axioms JsProof.Test262.DynamicCycle.reject
#print axioms JsProof.Test262.DynamicCycle.reject_once
#print axioms JsProof.Test262.DynamicCycle.reject_successful
#print axioms JsProof.Test262.DynamicCycle.lower
#print axioms JsProof.Test262.DynamicCycle.gather
#print axioms JsProof.Test262.DynamicCycle.fulfill
#print axioms JsProof.Test262.DynamicCycle.body
#print axioms JsProof.Test262.DynamicCycle.step
#print axioms JsProof.Test262.DynamicCycle.consume
#print axioms JsProof.Test262.DynamicCycle.catch_rejection
#print axioms JsProof.Test262.DynamicCycle.initial
#print axioms JsProof.Test262.DynamicCycle.settled
#print axioms JsProof.Test262.DynamicCycle.sleeping
#print axioms JsProof.Test262.DynamicCycle.done
#print axioms JsProof.Test262.DynamicCycle.aResumed
#print axioms JsProof.Test262.DynamicCycle.cStarted
#print axioms JsProof.Test262.DynamicCycle.cResumed
#print axioms JsProof.Test262.DynamicCycle.bStarted
#print axioms JsProof.Test262.DynamicCycle.bResumed
#print axioms JsProof.Test262.DynamicCycle.escaped
#print axioms JsProof.Test262.DynamicCycle.published
#print axioms JsProof.Test262.DynamicCycle.caught
#print axioms JsProof.Test262.DynamicCycle.Trace
#print axioms JsProof.Test262.DynamicCycle.trace
#print axioms JsProof.Test262.DynamicCycle.Stopped
#print axioms JsProof.Test262.DynamicCycle.stopped
#print axioms JsProof.Test262.DynamicCycle.Stopped.separated
#print axioms JsProof.Test262.DynamicCycle.Edition
#print axioms JsProof.Test262.DynamicCycle.redirect
#print axioms JsProof.Test262.DynamicCycle.answer
#print axioms JsProof.Test262.DynamicCycle.evaluateRoot
#print axioms JsProof.Test262.DynamicCycle.evaluate
#print axioms JsProof.Test262.DynamicCycle.has_root
#print axioms JsProof.Test262.DynamicCycle.editions
#print axioms JsProof.Test262.DynamicCycle.no_root
#print axioms JsProof.Test262.DynamicCycle.cached
#print axioms JsProof.Test262.DynamicCycle.installs
#print axioms JsProof.Test262.DynamicCycle.request
#print axioms JsProof.Test262.DynamicCycle.forward
#print axioms JsProof.Test262.DynamicCycle.second
#print axioms JsProof.Test262.DynamicCycle.added
#print axioms JsProof.Test262.DynamicCycle.replayed
#print axioms JsProof.Test262.DynamicCycle.subscribed
#print axioms JsProof.Test262.DynamicCycle.notified
#print axioms JsProof.Test262.DynamicCycle.finalState
#print axioms JsProof.Test262.DynamicCycle.Reentered
#print axioms JsProof.Test262.DynamicCycle.reentered
#print axioms JsProof.Test262.DynamicCycle.returns_same
#print axioms JsProof.Test262.DynamicCycle.bypass
#print axioms JsProof.Test262.DynamicCycle.Files
#print axioms JsProof.Test262.DynamicCycle.edge
#print axioms JsProof.Test262.DynamicCycle.imports
#print axioms JsProof.Test262.DynamicCycle.Reads
#print axioms JsProof.Test262.DynamicCycle.edges
#print axioms JsProof.Test262.DynamicCycle.pause
#print axioms JsProof.Test262.DynamicCycle.rest
#print axioms JsProof.Test262.DynamicCycle.readModule
#print axioms JsProof.Test262.DynamicCycle.Source
#print axioms JsProof.Test262.DynamicCycle.sourced
#print axioms JsProof.Test262.DynamicCycle.Source.rejecting
#print axioms JsProof.Test262.DynamicCycle.vertices
#print axioms JsProof.Test262.DynamicCycle.nameAt
#print axioms JsProof.Test262.DynamicCycle.requests
#print axioms JsProof.Test262.DynamicCycle.db
#print axioms JsProof.Test262.DynamicCycle.parseGraph
#print axioms JsProof.Test262.DynamicCycle.Linked
#print axioms JsProof.Test262.DynamicCycle.linked
#print axioms JsProof.Test262.DynamicCycle.Attempt
#print axioms JsProof.Test262.DynamicCycle.attempt
#print axioms JsProof.Test262.DynamicCycle.inspect
#print axioms JsProof.Test262.DynamicCycle.same
#print axioms JsProof.Test262.DynamicCycle.Program
#print axioms JsProof.Test262.DynamicCycle.parse
#print axioms JsProof.Test262.DynamicCycle.script
#print axioms JsProof.Test262.DynamicCycle.Parsed
#print axioms JsProof.Test262.DynamicCycle.both
#print axioms JsProof.Test262.DynamicCycle.reach
#print axioms JsProof.Test262.DynamicCycle.reaches
#print axioms JsProof.Test262.DynamicCycle.initialImport
#print axioms JsProof.Test262.DynamicCycle.thrown
#print axioms JsProof.Test262.DynamicCycle.isError
#print axioms JsProof.Test262.DynamicCycle.errorText
#print axioms JsProof.Test262.DynamicCycle.initialChecks
#print axioms JsProof.Test262.DynamicCycle.finalChecks
#print axioms JsProof.Test262.DynamicCycle.properties
#print axioms JsProof.Test262.DynamicCycle.checks_iff
#print axioms JsProof.Test262.DynamicCycle.identity_iff
#print axioms JsProof.Test262.DynamicCycle.Report
#print axioms JsProof.Test262.DynamicCycle.sent
#print axioms JsProof.Test262.DynamicCycle.run
#print axioms JsProof.Test262.DynamicCycle.Observed
#print axioms JsProof.Test262.DynamicCycle.observed
#print axioms JsProof.Test262.DynamicCycle.program
#print axioms JsProof.Test262.DynamicCycle.check
#print axioms JsProof.Test262.DynamicCycle.Completed
#print axioms JsProof.Test262.DynamicCycle.complete
#print axioms JsProof.Test262.DynamicCycle.agree
#print axioms JsProof.Test262.DynamicCycle.Completed.identical
#print axioms JsProof.Test262.DynamicCycle.Pass
#print axioms JsProof.Test262.DynamicCycle.sound
#print axioms JsProof.Test262.DynamicCycle.Tests.positive
#print axioms JsProof.Test262.DynamicCycle.Tests.wrong_back_edge
#print axioms JsProof.Test262.DynamicCycle.Tests.wrong_message
#print axioms JsProof.Test262.DynamicCycle.Tests.restricted_throw
#print axioms JsProof.Test262.DynamicCycle.Tests.binding
#print axioms JsProof.Test262.DynamicCycle.Tests.missing_identity
#print axioms JsProof.Test262.DynamicCycle.Tests.wrong_identity
#print axioms JsProof.Test262.DynamicCycle.Tests.side_effect
#print axioms JsProof.Test262.DynamicCycle.Tests.same_message_isnt_identity
#print axioms JsProof.Test262.DynamicCycle.Tests.initial_failure
#print axioms JsProof.Test262.DynamicCycle.Tests.synchronous_failure
