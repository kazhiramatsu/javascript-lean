import Test262AsyncAtomicRace
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncAtomicRace.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p

def lead :=
  "assert.sameValue(typeof Atomics.waitAsync, 'function', 'The value of `typeof Atomics.waitAsync` is \"function\"');"



def program (count := "1") (msg := "ok") (running := "${RUNNING}") (timeout := "NaN")
    (bridge := " ") (arg := "0") (cap := "2") (wait := "await ") :=
  lead ++ "const RUNNING=1;$262.agent.start(`$262.agent.receiveBroadcast(async" ++ bridge ++
    "(sab)=>{ const i32a=new Int32Array(sab);Atomics.add(i32a," ++ running ++
    ",1);$262.agent.report(" ++ wait ++ "Atomics.waitAsync(i32a,0," ++ arg ++ "," ++ timeout ++
    ").value);$262.agent.leaving();});`);" ++
    "const i32a=new Int32Array(new SharedArrayBuffer(Int32Array.BYTES_PER_ELEMENT*" ++ cap ++
    "));$262.agent.safeBroadcastAsync(i32a,RUNNING,1).then(async agentCount=>{" ++
    "assert.sameValue(agentCount,1,'counter');assert.sameValue(Atomics.notify(i32a,0)," ++ count ++
    ",'count');assert.sameValue(await $262.agent.getReportAsync(),'" ++ msg ++
    "','status');}).then($DONE,$DONE);"
def correct : Program := ⟨.cells,1,GeneratorMeta.ascii "ok"⟩
example : test (program (count := "1")) true = true := by kernel_rfl
example : decideRoute correct 10 .beforeFirst = some AsyncAtomicAgent.unit := by kernel_rfl
example : decideRoute correct 7 .beforeSecond = some AsyncAtomicAgent.unit := by kernel_rfl
example : decideRoute correct 4 .beforeNotify = some AsyncAtomicAgent.unit := by kernel_rfl
example : decideRoute correct 0 .missed = some failed := by kernel_rfl
example : decideRoute {correct with count := 0} 0 .missed = none := by kernel_rfl
example : decideRoute {correct with answer := []} 1 .beforeNotify = some failed := by kernel_rfl
example : (applySchedule (schedule 0 .missed) clear none).2.events = [] := by kernel_rfl
example : (applySchedule (schedule 0 .missed) clear none).2.waiting 0 = [pending 1] := by kernel_rfl
example : deliver 0 (sent 1) waiting = none := by kernel_rfl
example : (notify 0 0 .unlimited [2,1] [3] clear).2.events = [sent 2,sent 1] := by kernel_rfl
example : (notify 0 0 .unlimited [2,1] [3] clear).2.waiting 0 = [pending 3] := by kernel_rfl
example : (notify 0 0 (.finite 1) [1,2] [] clear).2.waiting 0 = [pending 2] := by kernel_rfl
example : (stalled 1).phase 42 = .pendingJob := by kernel_rfl
#guard test (program (cap := "4")) == true
#guard test (program "0") == false
#guard test (program (msg := "timed-out")) == false
#guard test (program (running := "${missing}")) == false
#guard test (program (timeout := "0")) == false
#guard test (program (arg := "1")) == false
#guard test (program (wait := "")) == false
#guard test (program (bridge := "\n")) == false
#guard test (program (cap := "2") ++ ";") == false


end JsProof.Test262.AsyncAtomicRace.Tests

#print axioms JsProof.Test262.AsyncAtomicRace.WaitState
#print axioms JsProof.Test262.AsyncAtomicRace.pending
#print axioms JsProof.Test262.AsyncAtomicRace.sent
#print axioms JsProof.Test262.AsyncAtomicRace.owner
#print axioms JsProof.Test262.AsyncAtomicRace.enroll
#print axioms JsProof.Test262.AsyncAtomicRace.enrolled
#print axioms JsProof.Test262.AsyncAtomicRace.individual
#print axioms JsProof.Test262.AsyncAtomicRace.notify
#print axioms JsProof.Test262.AsyncAtomicRace.mapped
#print axioms JsProof.Test262.AsyncAtomicRace.enough
#print axioms JsProof.Test262.AsyncAtomicRace.Cut
#print axioms JsProof.Test262.AsyncAtomicRace.at_cut
#print axioms JsProof.Test262.AsyncAtomicRace.Cut.all_iff
#print axioms JsProof.Test262.AsyncAtomicRace.member
#print axioms JsProof.Test262.AsyncAtomicRace.Cut.every
#print axioms JsProof.Test262.AsyncAtomicRace.Cut.pending
#print axioms JsProof.Test262.AsyncAtomicRace.Cut.stable
#print axioms JsProof.Test262.AsyncAtomicRace.object
#print axioms JsProof.Test262.AsyncAtomicRace.waiting
#print axioms JsProof.Test262.AsyncAtomicRace.suspended
#print axioms JsProof.Test262.AsyncAtomicRace.deliver
#print axioms JsProof.Test262.AsyncAtomicRace.wrong_realm
#print axioms JsProof.Test262.AsyncAtomicRace.awakened
#print axioms JsProof.Test262.AsyncAtomicRace.reporting
#print axioms JsProof.Test262.AsyncAtomicRace.exited
#print axioms JsProof.Test262.AsyncAtomicRace.awakened_once
#print axioms JsProof.Test262.AsyncAtomicRace.resumed
#print axioms JsProof.Test262.AsyncAtomicRace.Phase
#print axioms JsProof.Test262.AsyncAtomicRace.Phase.state
#print axioms JsProof.Test262.AsyncAtomicRace.Phase.messages
#print axioms JsProof.Test262.AsyncAtomicRace.Tick
#print axioms JsProof.Test262.AsyncAtomicRace.Steps
#print axioms JsProof.Test262.AsyncAtomicRace.no_duplicate
#print axioms JsProof.Test262.AsyncAtomicRace.remaining
#print axioms JsProof.Test262.AsyncAtomicRace.cost
#print axioms JsProof.Test262.AsyncAtomicRace.progress
#print axioms JsProof.Test262.AsyncAtomicRace.ends
#print axioms JsProof.Test262.AsyncAtomicRace.Place
#print axioms JsProof.Test262.AsyncAtomicRace.Event
#print axioms JsProof.Test262.AsyncAtomicRace.spins
#print axioms JsProof.Test262.AsyncAtomicRace.afterAdd
#print axioms JsProof.Test262.AsyncAtomicRace.schedule
#print axioms JsProof.Test262.AsyncAtomicRace.project
#print axioms JsProof.Test262.AsyncAtomicRace.applySchedule
#print axioms JsProof.Test262.AsyncAtomicRace.earlier
#print axioms JsProof.Test262.AsyncAtomicRace.later
#print axioms JsProof.Test262.AsyncAtomicRace.replayed
#print axioms JsProof.Test262.AsyncAtomicRace.clear
#print axioms JsProof.Test262.AsyncAtomicRace.accepted
#print axioms JsProof.Test262.AsyncAtomicRace.earlier_owner
#print axioms JsProof.Test262.AsyncAtomicRace.race
#print axioms JsProof.Test262.AsyncAtomicRace.notified
#print axioms JsProof.Test262.AsyncAtomicRace.lost
#print axioms JsProof.Test262.AsyncAtomicRace.counters
#print axioms JsProof.Test262.AsyncAtomicRace.merged
#print axioms JsProof.Test262.AsyncAtomicRace.sequential
#print axioms JsProof.Test262.AsyncAtomicRace.counter
#print axioms JsProof.Test262.AsyncAtomicRace.access
#print axioms JsProof.Test262.AsyncAtomicRace.infinite
#print axioms JsProof.Test262.AsyncAtomicRace.physical
#print axioms JsProof.Test262.AsyncAtomicRace.failed
#print axioms JsProof.Test262.AsyncAtomicRace.Caught
#print axioms JsProof.Test262.AsyncAtomicRace.caught
#print axioms JsProof.Test262.AsyncAtomicRace.Caught.unique
#print axioms JsProof.Test262.AsyncAtomicRace.Delivered
#print axioms JsProof.Test262.AsyncAtomicRace.delivered
#print axioms JsProof.Test262.AsyncAtomicRace.Clock
#print axioms JsProof.Test262.AsyncAtomicRace.Serviced
#print axioms JsProof.Test262.AsyncAtomicRace.Completed
#print axioms JsProof.Test262.AsyncAtomicRace.monotone
#print axioms JsProof.Test262.AsyncAtomicRace.final
#print axioms JsProof.Test262.AsyncAtomicRace.completion_iff
#print axioms JsProof.Test262.AsyncAtomicRace.stalled
#print axioms JsProof.Test262.AsyncAtomicRace.needs_service
#print axioms JsProof.Test262.AsyncAtomicRace.prompt
#print axioms JsProof.Test262.AsyncAtomicRace.possible
#print axioms JsProof.Test262.AsyncAtomicRace.single_report
#print axioms JsProof.Test262.AsyncAtomicRace.Program
#print axioms JsProof.Test262.AsyncAtomicRace.decideRoute
#print axioms JsProof.Test262.AsyncAtomicRace.Ready
#print axioms JsProof.Test262.AsyncAtomicRace.Missed
#print axioms JsProof.Test262.AsyncAtomicRace.run
#print axioms JsProof.Test262.AsyncAtomicRace.Runs
#print axioms JsProof.Test262.AsyncAtomicRace.run_iff
#print axioms JsProof.Test262.AsyncAtomicRace.Runs.success_iff
#print axioms JsProof.Test262.AsyncAtomicRace.Acknowledged
#print axioms JsProof.Test262.AsyncAtomicRace.Runs.ack
#print axioms JsProof.Test262.AsyncAtomicRace.Runs.counterexample
#print axioms JsProof.Test262.AsyncAtomicRace.Polling
#print axioms JsProof.Test262.AsyncAtomicRace.Repeated
#print axioms JsProof.Test262.AsyncAtomicRace.First
#print axioms JsProof.Test262.AsyncAtomicRace.first_hit
#print axioms JsProof.Test262.AsyncAtomicRace.First.unique
#print axioms JsProof.Test262.AsyncAtomicRace.received
#print axioms JsProof.Test262.AsyncAtomicRace.Success
#print axioms JsProof.Test262.AsyncAtomicRace.Runs.observation_iff
#print axioms JsProof.Test262.AsyncAtomicRace.immediate
#print axioms JsProof.Test262.AsyncAtomicRace.delayed
#print axioms JsProof.Test262.AsyncAtomicRace.retry
#print axioms JsProof.Test262.AsyncAtomicRace.available
#print axioms JsProof.Test262.AsyncAtomicRace.recovery
#print axioms JsProof.Test262.AsyncAtomicRace.Missed.probe
#print axioms JsProof.Test262.AsyncAtomicRace.lex
#print axioms JsProof.Test262.AsyncAtomicRace.startup
#print axioms JsProof.Test262.AsyncAtomicRace.worker
#print axioms JsProof.Test262.AsyncAtomicRace.verify
#print axioms JsProof.Test262.AsyncAtomicRace.continuation
#print axioms JsProof.Test262.AsyncAtomicRace.linked
#print axioms JsProof.Test262.AsyncAtomicRace.readProgram
#print axioms JsProof.Test262.AsyncAtomicRace.parse
#print axioms JsProof.Test262.AsyncAtomicRace.consumed
#print axioms JsProof.Test262.AsyncAtomicRace.Spawned
#print axioms JsProof.Test262.AsyncAtomicRace.generated
#print axioms JsProof.Test262.AsyncAtomicRace.succeeds
#print axioms JsProof.Test262.AsyncAtomicRace.check
#print axioms JsProof.Test262.AsyncAtomicRace.Effects
#print axioms JsProof.Test262.AsyncAtomicRace.succeeds_iff
#print axioms JsProof.Test262.AsyncAtomicRace.check_iff
#print axioms JsProof.Test262.AsyncAtomicRace.Pass
#print axioms JsProof.Test262.AsyncAtomicRace.pass_both
#print axioms JsProof.Test262.AsyncAtomicRace.pass_sloppy
#print axioms JsProof.Test262.AsyncAtomicRace.pass_strict
#print axioms JsProof.Test262.AsyncAtomicRace.replay
#print axioms JsProof.Test262.AsyncAtomicRace.Pass.classifies
#print axioms JsProof.Test262.AsyncAtomicRace.Pass.observes
#print axioms JsProof.Test262.AsyncAtomicRace.Pass.rejects
