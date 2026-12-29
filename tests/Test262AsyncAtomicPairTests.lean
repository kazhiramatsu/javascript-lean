import Test262AsyncAtomicPair
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncAtomicPair.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p

def lead :=
  "assert.sameValue(typeof Atomics.waitAsync, 'function', 'The value of `typeof Atomics.waitAsync` is \"function\"');"




def child (v name add argument label : String) (gap := " ") (running := "${RUNNING}")
    (finish := "leaving") :=
  "$262.agent.start(`$262.agent.receiveBroadcast(async" ++ gap ++ "(sab)=>{var " ++
    name ++ "=new " ++ v ++ "(sab);Atomics.add(" ++ name ++ "," ++ running ++ "," ++ add ++
    ");$262.agent.report('" ++ label ++ " ' + (await Atomics.waitAsync(" ++ name ++
    "," ++ argument ++ ").value));$262.agent." ++ finish ++ "();});`);"

def program (v := "Int32Array") (x := "i32a") (count := "NUMAGENT") (op := "1")
    (left := "0,0,undefined") (right := "0,0") (label := "B") (a := "A ok") (b := "B ok")
    (wake := "NOTIFYCOUNT") (index := "WAIT_INDEX") (sort := "reports.sort();")
    (workerIndex := "${RUNNING}") (len := "4") (before := "") (second := "await ")
    (gap := " ") :=
  lead ++ "const WAIT_INDEX=0;const RUNNING=1;const NUMAGENT=2;const NOTIFYCOUNT=2;" ++
    child v x op left "A" ++ before ++ child v x op right label gap workerIndex ++
    "const " ++ x ++ "=new " ++ v ++ "(new SharedArrayBuffer(" ++ v ++ ".BYTES_PER_ELEMENT*" ++
    len ++ "));$262.agent.safeBroadcastAsync(" ++ x ++ ",RUNNING," ++ count ++
    ").then(async (agentCount)=>{assert.sameValue(agentCount," ++ count ++
    ",'count');assert.sameValue(Atomics.notify(" ++ x ++ "," ++ index ++ "," ++ wake ++
    "),NOTIFYCOUNT,'w');const reports=[await $262.agent.getReportAsync()," ++ second ++
    "$262.agent.getReportAsync(),];" ++ sort ++ "assert.sameValue(reports[0],'" ++ a ++
    "','A');assert.sameValue(reports[1],'" ++ b ++ "','B');}).then($DONE,$DONE);"

def large (count := "BigInt(NUMAGENT)") (op := "1n") (x := "undefined,0n")
    (y := "undefined,0n") :=
  program "BigInt64Array" "i64a" count op x y

def correct : Program := ⟨.cells,.timeout,sequence .a⟩

#guard test (program (label := "B")) true
example : verify .cells .a (GeneratorMeta.ascii
  "$262.agent.receiveBroadcast(async(sab)=>{var i32a=new Int32Array(sab);Atomics.add(i32a,1,1);$262.agent.report('A '+(await Atomics.waitAsync(i32a,0,0,undefined).value));$262.agent.leaving();});") =
  some .timeout := by kernel_rfl
#guard test (large (op := "1n"))
example : decideRoute correct .a .neither .b = some AsyncAtomicAgent.unit := by kernel_rfl
example : decideRoute correct .b .neither .a = some AsyncAtomicAgent.unit := by kernel_rfl
example : decideRoute correct .a .second .a = some AsyncAtomicRace.failed := by kernel_rfl
example : decideRoute correct .b .both .b = some AsyncAtomicRace.failed := by kernel_rfl
example : decideRoute { correct with checks := sequence .b } .a .neither .b =
    some AsyncAtomicRace.failed := by kernel_rfl
example : (issued (central .b .a .second)).1 = 1 := by kernel_rfl
example : (issued (central .b .a .second)).2.waiting 0 = [AsyncAtomicRace.pending 2] := by kernel_rfl
example : (issued (central .a .b .neither)).2.events =
    [AsyncAtomicRace.sent 2,AsyncAtomicRace.sent 1] := by kernel_rfl
example : (wake .b .both).2.waiting 0 = [AsyncAtomicRace.pending 2,AsyncAtomicRace.pending 1] :=
  by kernel_rfl
example : ¬ Fair (fun x => AsyncAtomicRace.stalled x.id) := by
  intro ok
  exact AsyncAtomicRace.needs_service _ ((AsyncAtomicRace.completion_iff _).mpr (ok .a))

#guard test (program (left := "undefined,0") (right := "undefined,0"))
#guard test (large (x := "0,0n,undefined") (y := "0,0n"))
#guard !test (large (count := "NUMAGENT"))
#guard !test (large (op := "1"))
#guard !test (large (x := "undefined,0"))
#guard !test (program (gap := "\n"))
#guard !test (program (left := "0,0,0"))
#guard !test (program (left := "0,0"))
#guard !test (program (right := "undefined,0"))
#guard !test (program (right := "0,0,undefined"))
#guard !test (program (label := "A"))
#guard !test (program (workerIndex := "${NOTIFYCOUNT}"))
#guard !test (program (workerIndex := "0"))
#guard !test (program (before := "alert(0);"))
#guard !test (program (wake := "1"))
#guard !test (program (index := "RUNNING"))
#guard !test (program (second := ""))
#guard !test (program (sort := ""))
#guard !test (program (sort := "reports.reverse();"))
#guard !test (program (a := "B ok") (b := "A ok"))
#guard !test (program (len := "2"))
#guard !test (program (label := "B") ++ "throw 1;")

example : (issued (controlled .a true)).2.waiting 0 = [AsyncAtomicRace.pending 2] :=
  by kernel_rfl
example : (issued (controlled .b false)).2.events = [AsyncAtomicRace.sent 2,AsyncAtomicRace.sent 1] :=
  by kernel_rfl


end JsProof.Test262.AsyncAtomicPair.Tests

#print axioms JsProof.Test262.AsyncAtomicPair.Agent
#print axioms JsProof.Test262.AsyncAtomicPair.Agent.id
#print axioms JsProof.Test262.AsyncAtomicPair.Agent.other
#print axioms JsProof.Test262.AsyncAtomicPair.Agent.swap
#print axioms JsProof.Test262.AsyncAtomicPair.Agent.label
#print axioms JsProof.Test262.AsyncAtomicPair.Agent.message
#print axioms JsProof.Test262.AsyncAtomicPair.sequence
#print axioms JsProof.Test262.AsyncAtomicPair.boxed
#print axioms JsProof.Test262.AsyncAtomicPair.textual
#print axioms JsProof.Test262.AsyncAtomicPair.ordered
#print axioms JsProof.Test262.AsyncAtomicPair.messages
#print axioms JsProof.Test262.AsyncAtomicPair.stable
#print axioms JsProof.Test262.AsyncAtomicPair.sorted_iff
#print axioms JsProof.Test262.AsyncAtomicPair.Lag
#print axioms JsProof.Test262.AsyncAtomicPair.before
#print axioms JsProof.Test262.AsyncAtomicPair.after
#print axioms JsProof.Test262.AsyncAtomicPair.members
#print axioms JsProof.Test262.AsyncAtomicPair.distant
#print axioms JsProof.Test262.AsyncAtomicPair.remote
#print axioms JsProof.Test262.AsyncAtomicPair.wake
#print axioms JsProof.Test262.AsyncAtomicPair.all_waiters
#print axioms JsProof.Test262.AsyncAtomicPair.wakes_iff
#print axioms JsProof.Test262.AsyncAtomicPair.full
#print axioms JsProof.Test262.AsyncAtomicPair.one
#print axioms JsProof.Test262.AsyncAtomicPair.none_seen
#print axioms JsProof.Test262.AsyncAtomicPair.expected
#print axioms JsProof.Test262.AsyncAtomicPair.exact_count
#print axioms JsProof.Test262.AsyncAtomicPair.Form
#print axioms JsProof.Test262.AsyncAtomicPair.indexArg
#print axioms JsProof.Test262.AsyncAtomicPair.timeoutArg
#print axioms JsProof.Test262.AsyncAtomicPair.no_deadline
#print axioms JsProof.Test262.AsyncAtomicPair.indexed
#print axioms JsProof.Test262.AsyncAtomicPair.second
#print axioms JsProof.Test262.AsyncAtomicPair.increment
#print axioms JsProof.Test262.AsyncAtomicPair.afterOne
#print axioms JsProof.Test262.AsyncAtomicPair.counters
#print axioms JsProof.Test262.AsyncAtomicPair.loads
#print axioms JsProof.Test262.AsyncAtomicPair.atomic
#print axioms JsProof.Test262.AsyncAtomicPair.counter
#print axioms JsProof.Test262.AsyncAtomicPair.physical
#print axioms JsProof.Test262.AsyncAtomicPair.Reading
#print axioms JsProof.Test262.AsyncAtomicPair.enter
#print axioms JsProof.Test262.AsyncAtomicPair.entered
#print axioms JsProof.Test262.AsyncAtomicPair.Started
#print axioms JsProof.Test262.AsyncAtomicPair.started
#print axioms JsProof.Test262.AsyncAtomicPair.adopted
#print axioms JsProof.Test262.AsyncAtomicPair.read_total
#print axioms JsProof.Test262.AsyncAtomicPair.read_next
#print axioms JsProof.Test262.AsyncAtomicPair.resumed
#print axioms JsProof.Test262.AsyncAtomicPair.paired
#print axioms JsProof.Test262.AsyncAtomicPair.forwarded
#print axioms JsProof.Test262.AsyncAtomicPair.caught
#print axioms JsProof.Test262.AsyncAtomicPair.Clocks
#print axioms JsProof.Test262.AsyncAtomicPair.Fair
#print axioms JsProof.Test262.AsyncAtomicPair.Leads
#print axioms JsProof.Test262.AsyncAtomicPair.leads
#print axioms JsProof.Test262.AsyncAtomicPair.leader
#print axioms JsProof.Test262.AsyncAtomicPair.next
#print axioms JsProof.Test262.AsyncAtomicPair.nondecreasing
#print axioms JsProof.Test262.AsyncAtomicPair.repeated
#print axioms JsProof.Test262.AsyncAtomicPair.Arrival
#print axioms JsProof.Test262.AsyncAtomicPair.arrived
#print axioms JsProof.Test262.AsyncAtomicPair.Arrival.served
#print axioms JsProof.Test262.AsyncAtomicPair.Arrival.silent
#print axioms JsProof.Test262.AsyncAtomicPair.Arrival.unique
#print axioms JsProof.Test262.AsyncAtomicPair.Action
#print axioms JsProof.Test262.AsyncAtomicPair.central
#print axioms JsProof.Test262.AsyncAtomicPair.Action.owner
#print axioms JsProof.Test262.AsyncAtomicPair.localSteps
#print axioms JsProof.Test262.AsyncAtomicPair.process
#print axioms JsProof.Test262.AsyncAtomicPair.helper
#print axioms JsProof.Test262.AsyncAtomicPair.project
#print axioms JsProof.Test262.AsyncAtomicPair.merged
#print axioms JsProof.Test262.AsyncAtomicPair.realistic
#print axioms JsProof.Test262.AsyncAtomicPair.split
#print axioms JsProof.Test262.AsyncAtomicPair.partition
#print axioms JsProof.Test262.AsyncAtomicPair.issued
#print axioms JsProof.Test262.AsyncAtomicPair.issued_eq
#print axioms JsProof.Test262.AsyncAtomicPair.enroll_pair
#print axioms JsProof.Test262.AsyncAtomicPair.recovery
#print axioms JsProof.Test262.AsyncAtomicPair.controlled
#print axioms JsProof.Test262.AsyncAtomicPair.timing
#print axioms JsProof.Test262.AsyncAtomicPair.respects
#print axioms JsProof.Test262.AsyncAtomicPair.orderedWorker
#print axioms JsProof.Test262.AsyncAtomicPair.physicalWorker
#print axioms JsProof.Test262.AsyncAtomicPair.notifyWorker
#print axioms JsProof.Test262.AsyncAtomicPair.broadcasts
#print axioms JsProof.Test262.AsyncAtomicPair.blocked
#print axioms JsProof.Test262.AsyncAtomicPair.release
#print axioms JsProof.Test262.AsyncAtomicPair.Program
#print axioms JsProof.Test262.AsyncAtomicPair.output
#print axioms JsProof.Test262.AsyncAtomicPair.output_hit
#print axioms JsProof.Test262.AsyncAtomicPair.decideRoute
#print axioms JsProof.Test262.AsyncAtomicPair.Success
#print axioms JsProof.Test262.AsyncAtomicPair.Success.effect
#print axioms JsProof.Test262.AsyncAtomicPair.Lost
#print axioms JsProof.Test262.AsyncAtomicPair.run
#print axioms JsProof.Test262.AsyncAtomicPair.Runs
#print axioms JsProof.Test262.AsyncAtomicPair.run_iff
#print axioms JsProof.Test262.AsyncAtomicPair.Runs.either
#print axioms JsProof.Test262.AsyncAtomicPair.Runs.observation_iff
#print axioms JsProof.Test262.AsyncAtomicPair.lex
#print axioms JsProof.Test262.AsyncAtomicPair.startup
#print axioms JsProof.Test262.AsyncAtomicPair.again
#print axioms JsProof.Test262.AsyncAtomicPair.args
#print axioms JsProof.Test262.AsyncAtomicPair.worker
#print axioms JsProof.Test262.AsyncAtomicPair.verify
#print axioms JsProof.Test262.AsyncAtomicPair.Verified
#print axioms JsProof.Test262.AsyncAtomicPair.verified
#print axioms JsProof.Test262.AsyncAtomicPair.count
#print axioms JsProof.Test262.AsyncAtomicPair.annotation
#print axioms JsProof.Test262.AsyncAtomicPair.parent
#print axioms JsProof.Test262.AsyncAtomicPair.getReport
#print axioms JsProof.Test262.AsyncAtomicPair.assertion
#print axioms JsProof.Test262.AsyncAtomicPair.continuation
#print axioms JsProof.Test262.AsyncAtomicPair.linked
#print axioms JsProof.Test262.AsyncAtomicPair.readProgram
#print axioms JsProof.Test262.AsyncAtomicPair.parse
#print axioms JsProof.Test262.AsyncAtomicPair.consumed
#print axioms JsProof.Test262.AsyncAtomicPair.Spawned
#print axioms JsProof.Test262.AsyncAtomicPair.generated
#print axioms JsProof.Test262.AsyncAtomicPair.succeeds
#print axioms JsProof.Test262.AsyncAtomicPair.check
#print axioms JsProof.Test262.AsyncAtomicPair.Effects
#print axioms JsProof.Test262.AsyncAtomicPair.succeeds_iff
#print axioms JsProof.Test262.AsyncAtomicPair.check_iff
#print axioms JsProof.Test262.AsyncAtomicPair.Pass
#print axioms JsProof.Test262.AsyncAtomicPair.pass_both
#print axioms JsProof.Test262.AsyncAtomicPair.pass_sloppy
#print axioms JsProof.Test262.AsyncAtomicPair.pass_strict
#print axioms JsProof.Test262.AsyncAtomicPair.replay
#print axioms JsProof.Test262.AsyncAtomicPair.Runs.host
#print axioms JsProof.Test262.AsyncAtomicPair.Runs.exists_host
#print axioms JsProof.Test262.AsyncAtomicPair.Pass.classifies
#print axioms JsProof.Test262.AsyncAtomicPair.Pass.observes
#print axioms JsProof.Test262.AsyncAtomicPair.Pass.rejects
#print axioms JsProof.Test262.AsyncAtomicPair.Pass.noService
#print axioms JsProof.Test262.AsyncAtomicPair.Pass.controls
