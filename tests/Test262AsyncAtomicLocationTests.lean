import Test262AsyncAtomicLocation
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncAtomicLocation.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p

def lead :=
  "assert.sameValue(typeof Atomics.waitAsync, 'function', 'The value of `typeof Atomics.waitAsync` is \"function\"');"





def child (v name add arg position : String) (gap := " ") (running := "${RUNNING}")
    (timeout := "Infinity") :=
  "$262.agent.start(`$262.agent.receiveBroadcast(async" ++ gap ++ "(sab)=>{const " ++
    name ++ "=new " ++ v ++ "(sab);Atomics.add(" ++ name ++ "," ++ running ++ "," ++ add ++
    ");$262.agent.report(await Atomics.waitAsync(" ++ name ++ "," ++ position ++ "," ++ arg ++
    "," ++ timeout ++ ").value);$262.agent.leaving();});`);"

def alarm (x i n : String) :=
  "assert.sameValue(Atomics.notify(" ++ x ++ "," ++ i ++ ")," ++ n ++ ",'wake');"

def readReport (answer : String) :=
  "assert.sameValue(await $262.agent.getReportAsync(),'" ++ answer ++ "','report');"

def program (v := "Int32Array") (x := "i32a") (count := "NUMAGENT")
    (inc := "1") (arg := "0") (early := "0") (late := "2") (running := "${RUNNING}")
    (delay := "Infinity") (word := "4") (len := "5") (gap := " ") (n := "0")
    (target := "2") (first := "ok") (a := "1") (b := "1") (second := "ok") :=
  lead ++ "const NUMAGENT=2;const RUNNING=" ++ word ++ ";" ++
    child v x inc arg early ++ child v x inc arg late gap running delay ++
    "const " ++ x ++ "=new " ++ v ++ "(new SharedArrayBuffer(" ++ v ++ ".BYTES_PER_ELEMENT*" ++
    len ++ "));$262.agent.safeBroadcastAsync(" ++ x ++ ",RUNNING," ++ count ++
    ").then(async (agentCount)=>{assert.sameValue(agentCount," ++ count ++
    ",'count');" ++ alarm x "1" n ++ alarm x "3" "0" ++ alarm x target b ++
    readReport first ++ alarm x "0" a ++ readReport second ++ "}).then($DONE,$DONE);"

def large (count := "BigInt(NUMAGENT)") (op := "1n") (arg := "0n") :=
  program "BigInt64Array" "i64a" count op arg

#guard test (program (len := "5")) true
#guard test (large (arg := "0n"))
example : verify .words .b (GeneratorMeta.ascii
  "$262.agent.receiveBroadcast(async(sab)=>{const i64a=new BigInt64Array(sab);Atomics.add(i64a,4,1n);$262.agent.report(await Atomics.waitAsync(i64a,2,0n,Infinity).value);$262.agent.leaving();});") =
  some () := by kernel_rfl
example : route (canonical .cells) (.mk .a true .beforeB) = some .passed := by kernel_rfl
example : route (canonical .words) (.mk .b true .beforeB) = some .passed := by kernel_rfl
example : route (canonical .cells) (.mk .b true .between) = some .passed := by kernel_rfl
example : route (canonical .words) (.mk .b false .beforeB) = some .missB := by kernel_rfl
example : route (canonical .cells) (.mk .a true .late) = some .missA := by kernel_rfl
example : route (canonical .words) (.mk .a false .late) = some .missB := by kernel_rfl
example : point .cells .b = 8 := by kernel_rfl
example : point .words .b = 16 := by kernel_rfl
example : (record .words .stopA).counts = [0,0,1,0] := by kernel_rfl
example : (record .cells .stopB).counts = [0,0,0] := by kernel_rfl
example : (record .words .stopA).reports.length = 1 := by kernel_rfl
example : (record .words .stopB).reports.length = 0 := by kernel_rfl
example : (record .cells .justInTime).counts = [0,0,1,1] := by kernel_rfl
example : (record .words .stopA).state.waiting 0 = [AsyncAtomicRace.pending 1] := by kernel_rfl
example : (record .cells .stopB).state.waiting 8 = [AsyncAtomicRace.pending 2] := by kernel_rfl
example : resume .words Control.stopA.plan AsyncAtomicRace.clear [] = none := by kernel_rfl

#guard !test (program (gap := "\n"))
#guard !test (program (early := "2"))
#guard !test (program (late := "1"))
#guard !test (program (delay := "0"))
#guard !test (program (n := "1"))
#guard !test (program (a := "0"))
#guard !test (program (b := "0"))
#guard !test (program (len := "4"))
#guard !test (program (first := "no"))
#guard !test (program (second := "no"))
#guard !test (program (target := "0"))
#guard !test (program (target := "2,1"))
#guard !test (program (word := "1"))
#guard !test (program (running := "${NUMAGENT}"))
#guard !test (program (count := "BigInt(NUMAGENT)"))
#guard !test (program (len := "5") ++ "throw 1;")
#guard !test (large (count := "NUMAGENT"))
#guard !test (large (op := "1"))
#guard !test (large (arg := "0"))


end JsProof.Test262.AsyncAtomicLocation.Tests

#print axioms JsProof.Test262.AsyncAtomicLocation.layout
#print axioms JsProof.Test262.AsyncAtomicLocation.width
#print axioms JsProof.Test262.AsyncAtomicLocation.offset
#print axioms JsProof.Test262.AsyncAtomicLocation.location
#print axioms JsProof.Test262.AsyncAtomicLocation.position
#print axioms JsProof.Test262.AsyncAtomicLocation.point
#print axioms JsProof.Test262.AsyncAtomicLocation.data
#print axioms JsProof.Test262.AsyncAtomicLocation.count
#print axioms JsProof.Test262.AsyncAtomicLocation.view
#print axioms JsProof.Test262.AsyncAtomicLocation.cell
#print axioms JsProof.Test262.AsyncAtomicLocation.separate
#print axioms JsProof.Test262.AsyncAtomicLocation.request
#print axioms JsProof.Test262.AsyncAtomicLocation.count_access
#print axioms JsProof.Test262.AsyncAtomicLocation.word_access
#print axioms JsProof.Test262.AsyncAtomicLocation.gap_access
#print axioms JsProof.Test262.AsyncAtomicLocation.timeout
#print axioms JsProof.Test262.AsyncAtomicLocation.Queue
#print axioms JsProof.Test262.AsyncAtomicLocation.enroll
#print axioms JsProof.Test262.AsyncAtomicLocation.ring
#print axioms JsProof.Test262.AsyncAtomicLocation.flag
#print axioms JsProof.Test262.AsyncAtomicLocation.slot
#print axioms JsProof.Test262.AsyncAtomicLocation.signal
#print axioms JsProof.Test262.AsyncAtomicLocation.Frame
#print axioms JsProof.Test262.AsyncAtomicLocation.start
#print axioms JsProof.Test262.AsyncAtomicLocation.Frame.enterA
#print axioms JsProof.Test262.AsyncAtomicLocation.Frame.enterB
#print axioms JsProof.Test262.AsyncAtomicLocation.Frame.vacant
#print axioms JsProof.Test262.AsyncAtomicLocation.Frame.gap1
#print axioms JsProof.Test262.AsyncAtomicLocation.Frame.gap3
#print axioms JsProof.Test262.AsyncAtomicLocation.fire
#print axioms JsProof.Test262.AsyncAtomicLocation.Frame.noticeB
#print axioms JsProof.Test262.AsyncAtomicLocation.Frame.noticeA
#print axioms JsProof.Test262.AsyncAtomicLocation.counter
#print axioms JsProof.Test262.AsyncAtomicLocation.Entry
#print axioms JsProof.Test262.AsyncAtomicLocation.Weave
#print axioms JsProof.Test262.AsyncAtomicLocation.zeroReads
#print axioms JsProof.Test262.AsyncAtomicLocation.Together
#print axioms JsProof.Test262.AsyncAtomicLocation.Together.unique
#print axioms JsProof.Test262.AsyncAtomicLocation.read_zero
#print axioms JsProof.Test262.AsyncAtomicLocation.Weave.correct
#print axioms JsProof.Test262.AsyncAtomicLocation.physical
#print axioms JsProof.Test262.AsyncAtomicLocation.Time
#print axioms JsProof.Test262.AsyncAtomicLocation.Plan
#print axioms JsProof.Test262.AsyncAtomicLocation.Time.early
#print axioms JsProof.Test262.AsyncAtomicLocation.Time.timely
#print axioms JsProof.Test262.AsyncAtomicLocation.initial
#print axioms JsProof.Test262.AsyncAtomicLocation.initialized
#print axioms JsProof.Test262.AsyncAtomicLocation.Prefix
#print axioms JsProof.Test262.AsyncAtomicLocation.before
#print axioms JsProof.Test262.AsyncAtomicLocation.first_checks
#print axioms JsProof.Test262.AsyncAtomicLocation.later
#print axioms JsProof.Test262.AsyncAtomicLocation.Frame.later
#print axioms JsProof.Test262.AsyncAtomicLocation.resume
#print axioms JsProof.Test262.AsyncAtomicLocation.after_report
#print axioms JsProof.Test262.AsyncAtomicLocation.wrong_report
#print axioms JsProof.Test262.AsyncAtomicLocation.Branch
#print axioms JsProof.Test262.AsyncAtomicLocation.Plan.branch
#print axioms JsProof.Test262.AsyncAtomicLocation.timely_iff
#print axioms JsProof.Test262.AsyncAtomicLocation.middle
#print axioms JsProof.Test262.AsyncAtomicLocation.Early
#print axioms JsProof.Test262.AsyncAtomicLocation.early
#print axioms JsProof.Test262.AsyncAtomicLocation.Interrupt
#print axioms JsProof.Test262.AsyncAtomicLocation.stopped
#print axioms JsProof.Test262.AsyncAtomicLocation.Branch.outcome
#print axioms JsProof.Test262.AsyncAtomicLocation.Branch.reads
#print axioms JsProof.Test262.AsyncAtomicLocation.Parent
#print axioms JsProof.Test262.AsyncAtomicLocation.parent
#print axioms JsProof.Test262.AsyncAtomicLocation.Settled
#print axioms JsProof.Test262.AsyncAtomicLocation.settled
#print axioms JsProof.Test262.AsyncAtomicLocation.Parent.exactly
#print axioms JsProof.Test262.AsyncAtomicLocation.Progress
#print axioms JsProof.Test262.AsyncAtomicLocation.Progress.repeated
#print axioms JsProof.Test262.AsyncAtomicLocation.Branch.needs
#print axioms JsProof.Test262.AsyncAtomicLocation.Arrives
#print axioms JsProof.Test262.AsyncAtomicLocation.First.serviced
#print axioms JsProof.Test262.AsyncAtomicLocation.Arrives.required
#print axioms JsProof.Test262.AsyncAtomicLocation.Arrives.unique
#print axioms JsProof.Test262.AsyncAtomicLocation.arrived
#print axioms JsProof.Test262.AsyncAtomicLocation.published
#print axioms JsProof.Test262.AsyncAtomicLocation.Arrives.beforeA
#print axioms JsProof.Test262.AsyncAtomicLocation.Arrives.resume
#print axioms JsProof.Test262.AsyncAtomicLocation.Arrives.last
#print axioms JsProof.Test262.AsyncAtomicLocation.fair
#print axioms JsProof.Test262.AsyncAtomicLocation.possible
#print axioms JsProof.Test262.AsyncAtomicLocation.Control
#print axioms JsProof.Test262.AsyncAtomicLocation.Control.plan
#print axioms JsProof.Test262.AsyncAtomicLocation.Control.first
#print axioms JsProof.Test262.AsyncAtomicLocation.Action
#print axioms JsProof.Test262.AsyncAtomicLocation.Control.steps
#print axioms JsProof.Test262.AsyncAtomicLocation.Action.agent
#print axioms JsProof.Test262.AsyncAtomicLocation.localSteps
#print axioms JsProof.Test262.AsyncAtomicLocation.Branch.actions
#print axioms JsProof.Test262.AsyncAtomicLocation.owner
#print axioms JsProof.Test262.AsyncAtomicLocation.caller
#print axioms JsProof.Test262.AsyncAtomicLocation.project
#print axioms JsProof.Test262.AsyncAtomicLocation.woven
#print axioms JsProof.Test262.AsyncAtomicLocation.logged
#print axioms JsProof.Test262.AsyncAtomicLocation.Tape
#print axioms JsProof.Test262.AsyncAtomicLocation.collect
#print axioms JsProof.Test262.AsyncAtomicLocation.Branch.counts
#print axioms JsProof.Test262.AsyncAtomicLocation.Branch.reports
#print axioms JsProof.Test262.AsyncAtomicLocation.Branch.events
#print axioms JsProof.Test262.AsyncAtomicLocation.record
#print axioms JsProof.Test262.AsyncAtomicLocation.counted
#print axioms JsProof.Test262.AsyncAtomicLocation.requested
#print axioms JsProof.Test262.AsyncAtomicLocation.requests
#print axioms JsProof.Test262.AsyncAtomicLocation.events
#print axioms JsProof.Test262.AsyncAtomicLocation.remaining
#print axioms JsProof.Test262.AsyncAtomicLocation.distinct
#print axioms JsProof.Test262.AsyncAtomicLocation.Program
#print axioms JsProof.Test262.AsyncAtomicLocation.Program.checks
#print axioms JsProof.Test262.AsyncAtomicLocation.Program.answers
#print axioms JsProof.Test262.AsyncAtomicLocation.route
#print axioms JsProof.Test262.AsyncAtomicLocation.run
#print axioms JsProof.Test262.AsyncAtomicLocation.Runs
#print axioms JsProof.Test262.AsyncAtomicLocation.canonical
#print axioms JsProof.Test262.AsyncAtomicLocation.canonical_iff
#print axioms JsProof.Test262.AsyncAtomicLocation.routed
#print axioms JsProof.Test262.AsyncAtomicLocation.run_iff
#print axioms JsProof.Test262.AsyncAtomicLocation.Runs.accepts
#print axioms JsProof.Test262.AsyncAtomicLocation.Observation
#print axioms JsProof.Test262.AsyncAtomicLocation.Observation.calls
#print axioms JsProof.Test262.AsyncAtomicLocation.Observation.unique
#print axioms JsProof.Test262.AsyncAtomicLocation.Runs.observation_iff
#print axioms JsProof.Test262.AsyncAtomicLocation.Runs.success_iff
#print axioms JsProof.Test262.AsyncAtomicLocation.Runs.control
#print axioms JsProof.Test262.AsyncAtomicLocation.recovery
#print axioms JsProof.Test262.AsyncAtomicLocation.binding
#print axioms JsProof.Test262.AsyncAtomicLocation.bound
#print axioms JsProof.Test262.AsyncAtomicLocation.expand
#print axioms JsProof.Test262.AsyncAtomicLocation.Expanded
#print axioms JsProof.Test262.AsyncAtomicLocation.expanded
#print axioms JsProof.Test262.AsyncAtomicLocation.worker
#print axioms JsProof.Test262.AsyncAtomicLocation.verify
#print axioms JsProof.Test262.AsyncAtomicLocation.Verified
#print axioms JsProof.Test262.AsyncAtomicLocation.verified
#print axioms JsProof.Test262.AsyncAtomicLocation.lex
#print axioms JsProof.Test262.AsyncAtomicLocation.startup
#print axioms JsProof.Test262.AsyncAtomicLocation.create
#print axioms JsProof.Test262.AsyncAtomicLocation.make
#print axioms JsProof.Test262.AsyncAtomicLocation.handshake
#print axioms JsProof.Test262.AsyncAtomicLocation.notice
#print axioms JsProof.Test262.AsyncAtomicLocation.assertion
#print axioms JsProof.Test262.AsyncAtomicLocation.continuation
#print axioms JsProof.Test262.AsyncAtomicLocation.linked
#print axioms JsProof.Test262.AsyncAtomicLocation.readProgram
#print axioms JsProof.Test262.AsyncAtomicLocation.parse
#print axioms JsProof.Test262.AsyncAtomicLocation.consumed
#print axioms JsProof.Test262.AsyncAtomicLocation.Spawned
#print axioms JsProof.Test262.AsyncAtomicLocation.generated
#print axioms JsProof.Test262.AsyncAtomicLocation.succeeds
#print axioms JsProof.Test262.AsyncAtomicLocation.check
#print axioms JsProof.Test262.AsyncAtomicLocation.Effects
#print axioms JsProof.Test262.AsyncAtomicLocation.succeeds_iff
#print axioms JsProof.Test262.AsyncAtomicLocation.check_iff
#print axioms JsProof.Test262.AsyncAtomicLocation.Pass
#print axioms JsProof.Test262.AsyncAtomicLocation.pass_both
#print axioms JsProof.Test262.AsyncAtomicLocation.pass_sloppy
#print axioms JsProof.Test262.AsyncAtomicLocation.pass_strict
#print axioms JsProof.Test262.AsyncAtomicLocation.replay
#print axioms JsProof.Test262.AsyncAtomicLocation.Pass.classifies
#print axioms JsProof.Test262.AsyncAtomicLocation.Pass.control
#print axioms JsProof.Test262.AsyncAtomicLocation.Pass.positive
#print axioms JsProof.Test262.AsyncAtomicLocation.Pass.notTooLate
#print axioms JsProof.Test262.AsyncAtomicLocation.Pass.early
#print axioms JsProof.Test262.AsyncAtomicLocation.Pass.interrupted
