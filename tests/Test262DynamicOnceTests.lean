import Test262DynamicOnce
import Test262Reflexivity
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 36000
set_option maxHeartbeats 5000000

namespace JsProof.Test262.DynamicOnce.Tests
private def pre := "var global=fnGlobalObject();"
private def request := "import('./reader.js')"
private def parallel := "Promise.all([" ++ request ++ "," ++ request ++ ",]).then(async()=>{"
private def serial := "await " ++ request ++ ";"
private def verify (n : String) := "assert.sameValue(global.score," ++ n ++ ");})"
private def finish := ".then($DONE,$DONE);"
private def count := "global.score++;"
private def initial := "typeof global.score==='undefined'"
private def seed := "{global.score=0;}"
private def before := pre ++ "var isFirstScript=" ++ initial ++ ";if(isFirstScript)" ++ seed
private def after := ";if(isFirstScript){p" ++ finish ++ "}"
private def localScript (n : String) := before ++ count ++ "var p=" ++ parallel ++ serial ++ serial ++
    verify n ++ after
private def self (s : String) : List Modules.File := [⟨"./reader.js",s⟩]

theorem two : ∀ strict, Pass .self strict (self (localScript "2")) := sound (by kernel_rfl)

private def fixture := "export default null;var global=Function('return this;')();if(global.score){throw new Error('again');}global.score=23;if(global.score!==23){throw new Error('missing');}"
private def load (s : String) : List Modules.File :=
  [⟨"./start.js",pre ++ parallel ++ serial ++ serial ++ verify "23" ++ finish⟩,⟨"./reader.js",s⟩]

theorem external : ∀ strict, Pass .dependency strict (load fixture) := sound (by kernel_rfl)

private def moduleInput := pre ++ "if(" ++ initial ++ ")" ++ seed ++ count ++ parallel ++
  serial ++ serial ++ verify "1" ++ finish

theorem one : ModulePass (self moduleInput) := moduleSound (by kernel_rfl)
theorem wrong_script : check .scriptSelf (self (localScript "1")) = false := by kernel_rfl
theorem wrong_module : check .moduleSelf (self (localScript "2")) = false := by kernel_rfl
theorem no_observer : check .scriptSelf
    (self (before ++ count ++ "var p=" ++ parallel ++ serial ++ serial ++ verify "2" ++ ";")) =
    false := by kernel_rfl
theorem skip_second : check .scriptSelf
    (self (before ++ count ++ "var p=" ++ parallel ++ serial ++ verify "2" ++ after)) =
    false := by kernel_rfl
theorem cross_domain : check .moduleSelf
    [⟨"./different.js",moduleInput⟩] = false := by kernel_rfl
theorem wrong_path : check .scriptSelf (self
    (before ++ count ++ "var p=" ++ parallel ++ serial ++ "await import('./other.js');" ++
    verify "2" ++ after)) = false := by kernel_rfl
theorem increment_line : check .scriptSelf (self
    (before ++ "global.score/*\n*/++;var p=" ++ parallel ++ serial ++ serial ++ verify "2" ++
    after)) = false := by kernel_rfl
theorem async_line : check .scriptSelf (self
    (before ++ count ++ "var p=Promise.all([" ++ request ++ "," ++ request ++
    ",]).then(async\n()=>{" ++ serial ++ serial ++ verify "2" ++ after)) = false :=
  by kernel_rfl
theorem stale : check .dependency (load
    "export default null;var global=Function('return this;')();global.score=23;") = false :=
  by kernel_rfl
theorem extra : check .dependency (load (fixture ++ "global.score=24;")) = false :=
  by kernel_rfl
theorem harness : safe "__globalObject" = false := by kernel_rfl
theorem saved : safe "isFirstScript" = false := by kernel_rfl
theorem duplicate : ¬ Answers .moduleSelf ⟨false,false,false⟩ ⟨false,false,false⟩
    [⟨true,0⟩,⟨true,0⟩,⟨true,8⟩,⟨true,10⟩] := by
  intro h
  have ne : project true ([⟨true,0⟩,⟨true,0⟩,⟨true,8⟩,⟨true,10⟩].map reply) ≠
      (positions true ⟨false,false,false⟩).map reply := by decide
  exact ne h.1


end JsProof.Test262.DynamicOnce.Tests

#print axioms JsProof.Test262.DynamicOnce.Job
#print axioms JsProof.Test262.DynamicOnce.Engine
#print axioms JsProof.Test262.DynamicOnce.Batch
#print axioms JsProof.Test262.DynamicOnce.start
#print axioms JsProof.Test262.DynamicOnce.collect
#print axioms JsProof.Test262.DynamicOnce.paired
#print axioms JsProof.Test262.DynamicOnce.inner
#print axioms JsProof.Test262.DynamicOnce.Joined
#print axioms JsProof.Test262.DynamicOnce.joined
#print axioms JsProof.Test262.DynamicOnce.launch
#print axioms JsProof.Test262.DynamicOnce.adopt
#print axioms JsProof.Test262.DynamicOnce.waiting
#print axioms JsProof.Test262.DynamicOnce.resumeFirst
#print axioms JsProof.Test262.DynamicOnce.resumeSecond
#print axioms JsProof.Test262.DynamicOnce.forward
#print axioms JsProof.Test262.DynamicOnce.Report
#print axioms JsProof.Test262.DynamicOnce.finish
#print axioms JsProof.Test262.DynamicOnce.proceed
#print axioms JsProof.Test262.DynamicOnce.Schedule
#print axioms JsProof.Test262.DynamicOnce.Paused
#print axioms JsProof.Test262.DynamicOnce.paused
#print axioms JsProof.Test262.DynamicOnce.Reported
#print axioms JsProof.Test262.DynamicOnce.reported
#print axioms JsProof.Test262.DynamicOnce.Lane
#print axioms JsProof.Test262.DynamicOnce.lane
#print axioms JsProof.Test262.DynamicOnce.Lane.unique
#print axioms JsProof.Test262.DynamicOnce.Lane.unhandled
#print axioms JsProof.Test262.DynamicOnce.Lane.observed
#print axioms JsProof.Test262.DynamicOnce.Lane.internal
#print axioms JsProof.Test262.DynamicOnce.Profile
#print axioms JsProof.Test262.DynamicOnce.Client
#print axioms JsProof.Test262.DynamicOnce.safe
#print axioms JsProof.Test262.DynamicOnce.number
#print axioms JsProof.Test262.DynamicOnce.write
#print axioms JsProof.Test262.DynamicOnce.initial
#print axioms JsProof.Test262.DynamicOnce.post
#print axioms JsProof.Test262.DynamicOnce.conditional
#print axioms JsProof.Test262.DynamicOnce.firstProps
#print axioms JsProof.Test262.DynamicOnce.twiceProps
#print axioms JsProof.Test262.DynamicOnce.readHead
#print axioms JsProof.Test262.DynamicOnce.uninitialized
#print axioms JsProof.Test262.DynamicOnce.repeated
#print axioms JsProof.Test262.DynamicOnce.Start
#print axioms JsProof.Test262.DynamicOnce.script
#print axioms JsProof.Test262.DynamicOnce.before
#print axioms JsProof.Test262.DynamicOnce.before_module
#print axioms JsProof.Test262.DynamicOnce.Op
#print axioms JsProof.Test262.DynamicOnce.Op.project
#print axioms JsProof.Test262.DynamicOnce.Body
#print axioms JsProof.Test262.DynamicOnce.Body.project
#print axioms JsProof.Test262.DynamicOnce.counted
#print axioms JsProof.Test262.DynamicOnce.fixture
#print axioms JsProof.Test262.DynamicOnce.body
#print axioms JsProof.Test262.DynamicOnce.World
#print axioms JsProof.Test262.DynamicOnce.flag
#print axioms JsProof.Test262.DynamicOnce.step
#print axioms JsProof.Test262.DynamicOnce.model
#print axioms JsProof.Test262.DynamicOnce.execute
#print axioms JsProof.Test262.DynamicOnce.Ran
#print axioms JsProof.Test262.DynamicOnce.ran
#print axioms JsProof.Test262.DynamicOnce.unique
#print axioms JsProof.Test262.DynamicOnce.namespaceTable
#print axioms JsProof.Test262.DynamicOnce.Profile.listeners
#print axioms JsProof.Test262.DynamicOnce.Profile.helpers
#print axioms JsProof.Test262.DynamicOnce.Profile.value
#print axioms JsProof.Test262.DynamicOnce.Effects
#print axioms JsProof.Test262.DynamicOnce.verify
#print axioms JsProof.Test262.DynamicOnce.checkBody
#print axioms JsProof.Test262.DynamicOnce.effects
#print axioms JsProof.Test262.DynamicOnce.Effects.assertion
#print axioms JsProof.Test262.DynamicOnce.acquire
#print axioms JsProof.Test262.DynamicOnce.condition
#print axioms JsProof.Test262.DynamicOnce.increment
#print axioms JsProof.Test262.DynamicOnce.prelude
#print axioms JsProof.Test262.DynamicOnce.asyncHandler
#print axioms JsProof.Test262.DynamicOnce.notifications
#print axioms JsProof.Test262.DynamicOnce.ending
#print axioms JsProof.Test262.DynamicOnce.parse
#print axioms JsProof.Test262.DynamicOnce.scriptSource
#print axioms JsProof.Test262.DynamicOnce.moduleSource
#print axioms JsProof.Test262.DynamicOnce.scriptRead
#print axioms JsProof.Test262.DynamicOnce.moduleRead
#print axioms JsProof.Test262.DynamicOnce.both
#print axioms JsProof.Test262.DynamicOnce.Cache
#print axioms JsProof.Test262.DynamicOnce.evaluate
#print axioms JsProof.Test262.DynamicOnce.loaded
#print axioms JsProof.Test262.DynamicOnce.first_evaluation
#print axioms JsProof.Test262.DynamicOnce.unavailable
#print axioms JsProof.Test262.DynamicOnce.retained
#print axioms JsProof.Test262.DynamicOnce.Address
#print axioms JsProof.Test262.DynamicOnce.publish
#print axioms JsProof.Test262.DynamicOnce.published
#print axioms JsProof.Test262.DynamicOnce.subsequent
#print axioms JsProof.Test262.DynamicOnce.reply
#print axioms JsProof.Test262.DynamicOnce.repeatable
#print axioms JsProof.Test262.DynamicOnce.drain
#print axioms JsProof.Test262.DynamicOnce.serviced
#print axioms JsProof.Test262.DynamicOnce.positions
#print axioms JsProof.Test262.DynamicOnce.uniquePositions
#print axioms JsProof.Test262.DynamicOnce.project
#print axioms JsProof.Test262.DynamicOnce.Profile.internal
#print axioms JsProof.Test262.DynamicOnce.Profile.count
#print axioms JsProof.Test262.DynamicOnce.Answers
#print axioms JsProof.Test262.DynamicOnce.scripted
#print axioms JsProof.Test262.DynamicOnce.possible
#print axioms JsProof.Test262.DynamicOnce.splitCount
#print axioms JsProof.Test262.DynamicOnce.Answers.count
#print axioms JsProof.Test262.DynamicOnce.assertion
#print axioms JsProof.Test262.DynamicOnce.CompletedLane
#print axioms JsProof.Test262.DynamicOnce.Done
#print axioms JsProof.Test262.DynamicOnce.Effects.done
#print axioms JsProof.Test262.DynamicOnce.CompletedLane.unique
#print axioms JsProof.Test262.DynamicOnce.Parsed
#print axioms JsProof.Test262.DynamicOnce.read
#print axioms JsProof.Test262.DynamicOnce.parsed
#print axioms JsProof.Test262.DynamicOnce.Parsed.fixture_read
#print axioms JsProof.Test262.DynamicOnce.Parsed.dual
#print axioms JsProof.Test262.DynamicOnce.packet
#print axioms JsProof.Test262.DynamicOnce.dispatch
#print axioms JsProof.Test262.DynamicOnce.valid
#print axioms JsProof.Test262.DynamicOnce.check
#print axioms JsProof.Test262.DynamicOnce.Complete
#print axioms JsProof.Test262.DynamicOnce.Execution
#print axioms JsProof.Test262.DynamicOnce.Verified
#print axioms JsProof.Test262.DynamicOnce.verified
#print axioms JsProof.Test262.DynamicOnce.Execution.progress
#print axioms JsProof.Test262.DynamicOnce.Execution.post
#print axioms JsProof.Test262.DynamicOnce.Execution.twice
#print axioms JsProof.Test262.DynamicOnce.Execution.single
#print axioms JsProof.Test262.DynamicOnce.Execution.replay_guard
#print axioms JsProof.Test262.DynamicOnce.Execution.same_cache
#print axioms JsProof.Test262.DynamicOnce.ScriptKind
#print axioms JsProof.Test262.DynamicOnce.ScriptKind.profile
#print axioms JsProof.Test262.DynamicOnce.result
#print axioms JsProof.Test262.DynamicOnce.returnedPromise
#print axioms JsProof.Test262.DynamicOnce.Pass
#print axioms JsProof.Test262.DynamicOnce.ModulePass
#print axioms JsProof.Test262.DynamicOnce.sound
#print axioms JsProof.Test262.DynamicOnce.moduleSound
#print axioms JsProof.Test262.DynamicOnce.Tests.two
#print axioms JsProof.Test262.DynamicOnce.Tests.external
#print axioms JsProof.Test262.DynamicOnce.Tests.one
#print axioms JsProof.Test262.DynamicOnce.Tests.wrong_script
#print axioms JsProof.Test262.DynamicOnce.Tests.wrong_module
#print axioms JsProof.Test262.DynamicOnce.Tests.no_observer
#print axioms JsProof.Test262.DynamicOnce.Tests.skip_second
#print axioms JsProof.Test262.DynamicOnce.Tests.cross_domain
#print axioms JsProof.Test262.DynamicOnce.Tests.wrong_path
#print axioms JsProof.Test262.DynamicOnce.Tests.increment_line
#print axioms JsProof.Test262.DynamicOnce.Tests.async_line
#print axioms JsProof.Test262.DynamicOnce.Tests.stale
#print axioms JsProof.Test262.DynamicOnce.Tests.extra
#print axioms JsProof.Test262.DynamicOnce.Tests.harness
#print axioms JsProof.Test262.DynamicOnce.Tests.saved
#print axioms JsProof.Test262.DynamicOnce.Tests.duplicate
