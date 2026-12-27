import Test262DynamicClock
import Test262Reflexivity
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 42000
set_option maxHeartbeats 5500000

namespace JsProof.Test262.DynamicClock.Tests

private def graph (s lib : String) : List Modules.File := [⟨"./entry.js",s⟩,⟨"./timer.js",lib⟩]
private def origin := "var startTime=Date.now();"
private def tick := "endTime=Date.now()-startTime;"
private def caller := origin ++ "import(\"./timer.js\").then(imported"
private def body := "=>{var " ++ tick ++ "assert(imported.time>100," ++ lowerMessage ++
  ");assert(imported.time<=endTime," ++ upperMessage ++ ");}).then($DONE,$DONE);"
private def declaration := origin ++ "var endTime;export{endTime as time}"
private def loop := "while(true){" ++ tick ++ "if(endTime>100){break;}}"
private def dep := declaration ++ "/*\n*/" ++ loop

theorem ready : ∀ strict, Pass strict (graph (caller ++ body) dep) := sound (by kernel_rfl)
theorem noAsi : dependency (declaration ++ loop) = none := by kernel_rfl
theorem noArrowLine : script false (caller ++ "\n" ++ body) = none := by kernel_rfl
theorem extraExport : check (graph (caller ++ body) (dep ++ "export {startTime};")) = false :=
  by kernel_rfl
theorem noAppend : script true (caller ++ body ++ "$DONE();") = none := by kernel_rfl
theorem noModuleHtml : dependency ("<!--\n" ++ dep) = none := by kernel_rfl
theorem explicitSemi : dependency (declaration ++ ";" ++ loop) = some () := by kernel_rfl
theorem wrongMessage : piece true true '`' (bytes "${String(imported.time)} > 99`") = none :=
  by kernel_rfl
theorem missingPath : check [⟨"./entry.js",caller ++ body⟩,⟨"./other.js",dep⟩] = false :=
  by kernel_rfl

private def advancing : Clock
  | 0 => 5
  | 1 => 10
  | 2 => 110
  | _ => 111

theorem strictThreshold : run advancing 1 0 = none := by kernel_rfl
theorem secondPoll : run advancing 2 0 = some 1 := by kernel_rfl
theorem forward : passed advancing 1 = true := by kernel_rfl
theorem reversed : passed rollback 0 = false := by kernel_rfl
theorem message : (Message.upper 101 106).render = "101 > 106" := by kernel_rfl
theorem shortCircuit : inspect 100 101 = [(false,.lower 100)] := by kernel_rfl
theorem stalled (time n : Nat) : run (fun _ => time) n 0 = none := frozen _ _

end JsProof.Test262.DynamicClock.Tests

#print axioms JsProof.Test262.DynamicClock.Clock
#print axioms JsProof.Test262.DynamicClock.dateBound
#print axioms JsProof.Test262.DynamicClock.inner
#print axioms JsProof.Test262.DynamicClock.outer
#print axioms JsProof.Test262.DynamicClock.Bounded
#print axioms JsProof.Test262.DynamicClock.Ordered
#print axioms JsProof.Test262.DynamicClock.Progress
#print axioms JsProof.Test262.DynamicClock.threshold
#print axioms JsProof.Test262.DynamicClock.within
#print axioms JsProof.Test262.DynamicClock.bounded_number
#print axioms JsProof.Test262.DynamicClock.exact_difference
#print axioms JsProof.Test262.DynamicClock.threshold_iff
#print axioms JsProof.Test262.DynamicClock.within_iff
#print axioms JsProof.Test262.DynamicClock.enclosed
#print axioms JsProof.Test262.DynamicClock.Poll
#print axioms JsProof.Test262.DynamicClock.run
#print axioms JsProof.Test262.DynamicClock.Poll.first
#print axioms JsProof.Test262.DynamicClock.Poll.unique
#print axioms JsProof.Test262.DynamicClock.run_sound
#print axioms JsProof.Test262.DynamicClock.Poll.complete
#print axioms JsProof.Test262.DynamicClock.run_iff
#print axioms JsProof.Test262.DynamicClock.poll_by
#print axioms JsProof.Test262.DynamicClock.progress
#print axioms JsProof.Test262.DynamicClock.frozen
#print axioms JsProof.Test262.DynamicClock.skeleton
#print axioms JsProof.Test262.DynamicClock.db
#print axioms JsProof.Test262.DynamicClock.start
#print axioms JsProof.Test262.DynamicClock.elapsed
#print axioms JsProof.Test262.DynamicClock.stamp
#print axioms JsProof.Test262.DynamicClock.store
#print axioms JsProof.Test262.DynamicClock.Entered
#print axioms JsProof.Test262.DynamicClock.Initial
#print axioms JsProof.Test262.DynamicClock.distinct
#print axioms JsProof.Test262.DynamicClock.assign
#print axioms JsProof.Test262.DynamicClock.localValue
#print axioms JsProof.Test262.DynamicClock.Initial.beginLoop
#print axioms JsProof.Test262.DynamicClock.Tick
#print axioms JsProof.Test262.DynamicClock.tick
#print axioms JsProof.Test262.DynamicClock.Tick.writes
#print axioms JsProof.Test262.DynamicClock.Executes
#print axioms JsProof.Test262.DynamicClock.Executes.poll
#print axioms JsProof.Test262.DynamicClock.Poll.execute
#print axioms JsProof.Test262.DynamicClock.Executes.result
#print axioms JsProof.Test262.DynamicClock.Executes.unique
#print axioms JsProof.Test262.DynamicClock.Initial.observed
#print axioms JsProof.Test262.DynamicClock.Message
#print axioms JsProof.Test262.DynamicClock.Message.render
#print axioms JsProof.Test262.DynamicClock.Assertions
#print axioms JsProof.Test262.DynamicClock.inspect
#print axioms JsProof.Test262.DynamicClock.passed
#print axioms JsProof.Test262.DynamicClock.Timing
#print axioms JsProof.Test262.DynamicClock.Ordered.timing
#print axioms JsProof.Test262.DynamicClock.checked
#print axioms JsProof.Test262.DynamicClock.accepted_iff
#print axioms JsProof.Test262.DynamicClock.pending
#print axioms JsProof.Test262.DynamicClock.Finish
#print axioms JsProof.Test262.DynamicClock.completion_iff
#print axioms JsProof.Test262.DynamicClock.Finish.observed
#print axioms JsProof.Test262.DynamicClock.Finish.done_iff
#print axioms JsProof.Test262.DynamicClock.Finish.failed
#print axioms JsProof.Test262.DynamicClock.Finish.unique
#print axioms JsProof.Test262.DynamicClock.Finish.script
#print axioms JsProof.Test262.DynamicClock.success_iff
#print axioms JsProof.Test262.DynamicClock.no_callback
#print axioms JsProof.Test262.DynamicClock.lowerMessage
#print axioms JsProof.Test262.DynamicClock.upperMessage
#print axioms JsProof.Test262.DynamicClock.piece
#print axioms JsProof.Test262.DynamicClock.scan
#print axioms JsProof.Test262.DynamicClock.Scanned
#print axioms JsProof.Test262.DynamicClock.scanned
#print axioms JsProof.Test262.DynamicClock.originTokens
#print axioms JsProof.Test262.DynamicClock.elapsedTokens
#print axioms JsProof.Test262.DynamicClock.handlerTokens
#print axioms JsProof.Test262.DynamicClock.sourceTokens
#print axioms JsProof.Test262.DynamicClock.loopTokens
#print axioms JsProof.Test262.DynamicClock.terminate
#print axioms JsProof.Test262.DynamicClock.moduleTokens
#print axioms JsProof.Test262.DynamicClock.script
#print axioms JsProof.Test262.DynamicClock.dependency
#print axioms JsProof.Test262.DynamicClock.Parsed
#print axioms JsProof.Test262.DynamicClock.parsed
#print axioms JsProof.Test262.DynamicClock.prepare
#print axioms JsProof.Test262.DynamicClock.initial
#print axioms JsProof.Test262.DynamicClock.connect
#print axioms JsProof.Test262.DynamicClock.check
#print axioms JsProof.Test262.DynamicClock.Exact
#print axioms JsProof.Test262.DynamicClock.Finish.precision
#print axioms JsProof.Test262.DynamicClock.Ready
#print axioms JsProof.Test262.DynamicClock.Pass
#print axioms JsProof.Test262.DynamicClock.valid
#print axioms JsProof.Test262.DynamicClock.sound
#print axioms JsProof.Test262.DynamicClock.rollback
#print axioms JsProof.Test262.DynamicClock.rollback_failed
#print axioms JsProof.Test262.DynamicClock.Tests.ready
#print axioms JsProof.Test262.DynamicClock.Tests.noAsi
#print axioms JsProof.Test262.DynamicClock.Tests.noArrowLine
#print axioms JsProof.Test262.DynamicClock.Tests.extraExport
#print axioms JsProof.Test262.DynamicClock.Tests.noAppend
#print axioms JsProof.Test262.DynamicClock.Tests.noModuleHtml
#print axioms JsProof.Test262.DynamicClock.Tests.explicitSemi
#print axioms JsProof.Test262.DynamicClock.Tests.wrongMessage
#print axioms JsProof.Test262.DynamicClock.Tests.missingPath
#print axioms JsProof.Test262.DynamicClock.Tests.strictThreshold
#print axioms JsProof.Test262.DynamicClock.Tests.secondPoll
#print axioms JsProof.Test262.DynamicClock.Tests.forward
#print axioms JsProof.Test262.DynamicClock.Tests.reversed
#print axioms JsProof.Test262.DynamicClock.Tests.message
#print axioms JsProof.Test262.DynamicClock.Tests.shortCircuit
#print axioms JsProof.Test262.DynamicClock.Tests.stalled
