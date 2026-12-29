import Test262AtomicSignal
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicSignal.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p



def agent := "$262.agent."
def array := "const i32a=new Int32Array(new SharedArrayBuffer(Int32Array.BYTES_PER_ELEMENT*4));"
def beginWorker := agent ++ "start(`" ++ agent ++ "receiveBroadcast(function(sab){" ++
    "const i32a=new Int32Array(sab);Atomics.add(i32a,${RUNNING},1);"
def endWorker := agent ++ "leaving();});`);"
def timeout (kind : String) :=
  "const RUNNING=1;const TIMEOUT=" ++ agent ++ "timeouts." ++ kind ++ ";"
def waiter := "Atomics.wait(i32a,0,0,${TIMEOUT})"
def direct := beginWorker ++ agent ++ "report(" ++ waiter ++ ");" ++ endWorker
def watch := beginWorker ++ "const before=" ++ agent ++ "monotonicNow();const unpark=" ++
    waiter ++ ";const duration=" ++ agent ++ "monotonicNow()-before;" ++ agent ++
    "report(duration);" ++ agent ++ "report(unpark);" ++ endWorker
def ready :=
  agent ++ "safeBroadcast(i32a);" ++ agent ++ "waitUntil(i32a,RUNNING,1);" ++ agent ++ "tryYield();"
def pulse (limit result : String) :=
  "assert.sameValue(Atomics.notify(i32a,0" ++ limit ++ ")," ++ result ++ ",'amount');"
def answer := "assert.sameValue(" ++ agent ++ "getReport(),'ok','answer');"
def lapse := "const lapse=" ++ agent ++ "getReport();assert(lapse<TIMEOUT,'clock');"
def repeatOne := timeout "long" ++ direct ++ array.replace "*4" "*2" ++ ready ++
    pulse ",1" "1" ++ answer ++ pulse ",1" "0"
def absent := timeout "long" ++ direct.replace "wait(i32a,0" "wait(i32a,undefined" ++
    array ++ ready ++ pulse "" "1" ++ pulse "" "0" ++ answer
def elapsed := timeout "huge" ++ watch ++ array ++ ready ++ pulse "" "1" ++ lapse ++ answer
def big :=
  let script := timeout "huge" ++ array ++ watch ++ ready ++ pulse "" "1" ++ lapse ++ answer
  let script := (script.replace "i32a" "i64a").replace "Int32Array" "BigInt64Array"
  (((script.replace "},1)" "},1n)").replace "0,0," "0,0n,").replace "RUNNING,1)" "RUNNING,1n)")

#guard test repeatOne
#guard test repeatOne true
#guard test absent
#guard test absent true
#guard test elapsed
#guard test elapsed true
#guard test big
#guard test big true
#guard test (absent.replace "));$262.agent.leaving" ")); // index\n $262.agent.leaving")
#guard !test (absent.replace "undefined" "null")
#guard !test (absent.replace "undefined" "1")
#guard !test (absent.replace (pulse "" "0" ++ answer) (answer ++ pulse "" "0"))
#guard !test (absent.replace (pulse "" "0") (pulse "" "1"))
#guard !test (absent.replace (pulse "" "0") "")
#guard !test (absent.replace answer "")
#guard !test (absent.replace "RUNNING=1" "RUNNING=0")
#guard !test (absent.replace "${RUNNING}" "${other}")
#guard !test (repeatOne.replace "'ok'" "'timed-out'")
#guard !test (repeatOne.replace ",1,'amount'" ",0,'amount'")
#guard !test (repeatOne.replace "tryYield()" "tryYield(1)")
#guard !test (repeatOne.replace "${TIMEOUT}" "0")
#guard !test (repeatOne.replace "leaving();" "")
#guard !test (repeatOne.replace "start(`" "start(`side();")
#guard !test (repeatOne ++ "extra();")
#guard !test (big.replace "0n" "0")
#guard !test (big.replace "1n" "1")
#guard !test (big.replace "BigInt64Array" "BigUint64Array")
#guard !test (elapsed.replace "lapse<TIMEOUT" "lapse<=TIMEOUT")
#guard !test (elapsed.replace "monotonicNow()-before" "before-before")
#guard !test (elapsed.replace "report(duration)" "report(unpark)")
#guard !test (elapsed.replace "timeouts.huge" "timeouts.long")
#guard !test (elapsed.replace "Atomics.wait(" "Atomics.waitAsync(")
#guard !test (elapsed.replace "getReport();" "getReportAsync();")
#guard !test (elapsed.replace "new Int32Array(sab)" "new Int32Array(new SharedArrayBuffer(16))")

def blocking : Program := ⟨.cells,.absent,⟨.omitted,1⟩,AsyncAtomicNotify.notifiedText,
  some ⟨.omitted,0⟩⟩
def clocked : Program := ⟨.words,.elapsed,⟨.omitted,1⟩,AsyncAtomicNotify.notifiedText,none⟩

example : check blocking = true := by kernel_rfl
example : check clocked = true := by kernel_rfl
example : trace blocking .afterNotify fresh AsyncAtomicWoken.atLimit =
    some [.notice 0 false] := by kernel_rfl
example : trace blocking .beforeNotify fresh AsyncAtomicWake.atLimit =
    some [.notice 1 true,.notice 0 true,.get (GeneratorMeta.ascii "ok"),.status true] :=
  by kernel_rfl
example : trace clocked .beforeLoad fresh AsyncAtomicWoken.atLimit =
    some [.notice 1 true,.get (GeneratorMeta.ascii "10000"),.elapsed false] := by kernel_rfl
example : trace clocked .beforeNotify fresh AsyncAtomicWake.atLimit =
    some [.notice 1 true,.get (GeneratorMeta.ascii "200"),.elapsed true,
      .get (GeneratorMeta.ascii "ok"),.status true] := by kernel_rfl
example : (first .beforeLoad 4 2 .one fresh).2.events = [.wake 4] := by kernel_rfl
example : (first .afterNotify 4 2 .omitted fresh).1 = 0 := by kernel_rfl
example : (enroll 4 2 (first .afterNotify 4 2 .omitted fresh).2).waiting 2 =
    [.blocking 4] := by kernel_rfl
example : AsyncAtomicWoken.timely AsyncAtomicWoken.atLimit = some false := by kernel_rfl
example : AtomicAgent.View.words.layout.big = true := by kernel_rfl


end JsProof.Test262.AtomicSignal.Tests

#print axioms JsProof.Test262.AtomicSignal.Position
#print axioms JsProof.Test262.AtomicSignal.order
#print axioms JsProof.Test262.AtomicSignal.schedule
#print axioms JsProof.Test262.AtomicSignal.counters
#print axioms JsProof.Test262.AtomicSignal.merged
#print axioms JsProof.Test262.AtomicSignal.sequential
#print axioms JsProof.Test262.AtomicSignal.counter
#print axioms JsProof.Test262.AtomicSignal.physical
#print axioms JsProof.Test262.AtomicSignal.enroll
#print axioms JsProof.Test262.AtomicSignal.enter
#print axioms JsProof.Test262.AtomicSignal.count
#print axioms JsProof.Test262.AtomicSignal.wakes
#print axioms JsProof.Test262.AtomicSignal.first
#print axioms JsProof.Test262.AtomicSignal.Pulse
#print axioms JsProof.Test262.AtomicSignal.atCut
#print axioms JsProof.Test262.AtomicSignal.Pulse.unique
#print axioms JsProof.Test262.AtomicSignal.Pulse.once
#print axioms JsProof.Test262.AtomicSignal.Pulse.missed
#print axioms JsProof.Test262.AtomicSignal.Pulse.awakened
#print axioms JsProof.Test262.AtomicSignal.Style
#print axioms JsProof.Test262.AtomicSignal.Style.measures
#print axioms JsProof.Test262.AtomicSignal.Style.delay
#print axioms JsProof.Test262.AtomicSignal.Style.key
#print axioms JsProof.Test262.AtomicSignal.request
#print axioms JsProof.Test262.AtomicSignal.key_zero
#print axioms JsProof.Test262.AtomicSignal.Ready
#print axioms JsProof.Test262.AtomicSignal.gate
#print axioms JsProof.Test262.AtomicSignal.Program
#print axioms JsProof.Test262.AtomicSignal.compatible
#print axioms JsProof.Test262.AtomicSignal.complete
#print axioms JsProof.Test262.AtomicSignal.Checked
#print axioms JsProof.Test262.AtomicSignal.complete_iff
#print axioms JsProof.Test262.AtomicSignal.Check
#print axioms JsProof.Test262.AtomicSignal.Branch
#print axioms JsProof.Test262.AtomicSignal.ack
#print axioms JsProof.Test262.AtomicSignal.observations
#print axioms JsProof.Test262.AtomicSignal.classify
#print axioms JsProof.Test262.AtomicSignal.matchesStatus
#print axioms JsProof.Test262.AtomicSignal.repeatPulse
#print axioms JsProof.Test262.AtomicSignal.suffix
#print axioms JsProof.Test262.AtomicSignal.trace
#print axioms JsProof.Test262.AtomicSignal.repeat_ok
#print axioms JsProof.Test262.AtomicSignal.accepted
#print axioms JsProof.Test262.AtomicSignal.classified
#print axioms JsProof.Test262.AtomicSignal.success_iff
#print axioms JsProof.Test262.AtomicSignal.missed_iff
#print axioms JsProof.Test262.AtomicSignal.delayed_iff
#print axioms JsProof.Test262.AtomicSignal.readLog
#print axioms JsProof.Test262.AtomicSignal.reports
#print axioms JsProof.Test262.AtomicSignal.unread
#print axioms JsProof.Test262.AtomicSignal.goalMail
#print axioms JsProof.Test262.AtomicSignal.drains
#print axioms JsProof.Test262.AtomicSignal.parent
#print axioms JsProof.Test262.AtomicSignal.announced
#print axioms JsProof.Test262.AtomicSignal.posted
#print axioms JsProof.Test262.AtomicSignal.accounted
#print axioms JsProof.Test262.AtomicSignal.delivered
#print axioms JsProof.Test262.AtomicSignal.lex
#print axioms JsProof.Test262.AtomicSignal.delay
#print axioms JsProof.Test262.AtomicSignal.substText
#print axioms JsProof.Test262.AtomicSignal.decimal
#print axioms JsProof.Test262.AtomicSignal.expand
#print axioms JsProof.Test262.AtomicSignal.Expanded
#print axioms JsProof.Test262.AtomicSignal.expanded
#print axioms JsProof.Test262.AtomicSignal.startup
#print axioms JsProof.Test262.AtomicSignal.style
#print axioms JsProof.Test262.AtomicSignal.aligns
#print axioms JsProof.Test262.AtomicSignal.workerCall
#print axioms JsProof.Test262.AtomicSignal.measured
#print axioms JsProof.Test262.AtomicSignal.inspect
#print axioms JsProof.Test262.AtomicSignal.verify
#print axioms JsProof.Test262.AtomicSignal.Worker
#print axioms JsProof.Test262.AtomicSignal.verified
#print axioms JsProof.Test262.AtomicSignal.status
#print axioms JsProof.Test262.AtomicSignal.again
#print axioms JsProof.Test262.AtomicSignal.tail
#print axioms JsProof.Test262.AtomicSignal.continuation
#print axioms JsProof.Test262.AtomicSignal.linked
#print axioms JsProof.Test262.AtomicSignal.readProgram
#print axioms JsProof.Test262.AtomicSignal.parse
#print axioms JsProof.Test262.AtomicSignal.consumed
#print axioms JsProof.Test262.AtomicSignal.Spawned
#print axioms JsProof.Test262.AtomicSignal.generated
#print axioms JsProof.Test262.AtomicSignal.fresh
#print axioms JsProof.Test262.AtomicSignal.Physical
#print axioms JsProof.Test262.AtomicSignal.Observed
#print axioms JsProof.Test262.AtomicSignal.Reported
#print axioms JsProof.Test262.AtomicSignal.Executed
#print axioms JsProof.Test262.AtomicSignal.execute
#print axioms JsProof.Test262.AtomicSignal.success
#print axioms JsProof.Test262.AtomicSignal.tooLate
#print axioms JsProof.Test262.AtomicSignal.earlyNotice
#print axioms JsProof.Test262.AtomicSignal.MissPrefix
#print axioms JsProof.Test262.AtomicSignal.prefixFailure
#print axioms JsProof.Test262.AtomicSignal.Runs
#print axioms JsProof.Test262.AtomicSignal.run
#print axioms JsProof.Test262.AtomicSignal.run_iff
#print axioms JsProof.Test262.AtomicSignal.succeeds
#print axioms JsProof.Test262.AtomicSignal.check
#print axioms JsProof.Test262.AtomicSignal.Effects
#print axioms JsProof.Test262.AtomicSignal.succeeds_iff
#print axioms JsProof.Test262.AtomicSignal.check_iff
#print axioms JsProof.Test262.AtomicSignal.Pass
#print axioms JsProof.Test262.AtomicSignal.pass_both
#print axioms JsProof.Test262.AtomicSignal.pass_sloppy
#print axioms JsProof.Test262.AtomicSignal.pass_strict
#print axioms JsProof.Test262.AtomicSignal.replay
#print axioms JsProof.Test262.AtomicSignal.Pass.classifies
#print axioms JsProof.Test262.AtomicSignal.Pass.schedules
