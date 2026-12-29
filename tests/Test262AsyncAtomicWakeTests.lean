import Test262AsyncAtomicWake
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncAtomicWake.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p

def lead :=
  "assert.sameValue(typeof Atomics.waitAsync, 'function', 'The value of `typeof Atomics.waitAsync` is \"function\"');"




def program (op := "") (view := "i32a") (ctor := "Int32Array") (suf := "")
    (delay := "${TIMEOUT}") (limit := "small") (count := "0")
    (testOp := ">=") (status := "timed-out") (arg := "0") (mark := "${RUNNING}")
    (bridge := " ") (msg := "duration") (clock := "monotonicNow") (expect := "TIMEOUT")
    (cap := "4") (finish := "$DONE") (pause := "await ") (release := "leaving") :=
  lead ++ "const RUNNING=1;const TIMEOUT=$262.agent.timeouts." ++ limit ++
    ";const " ++ view ++ "=new " ++ ctor ++ "(new SharedArrayBuffer(" ++ ctor ++
    ".BYTES_PER_ELEMENT*" ++ cap ++ "));$262.agent.start(`$262.agent.receiveBroadcast(async" ++
    bridge ++ "(sab)=>{const " ++ view ++ "=new " ++ ctor ++ "(sab); Atomics.add(" ++
    view ++ "," ++ mark ++ ",1" ++ suf ++ ");const before=$262.agent.monotonicNow();" ++
    "const unpark=" ++ pause ++ "Atomics.waitAsync(" ++ view ++ ",0," ++ arg ++ suf ++
    "," ++ delay ++ ").value;const duration=$262.agent." ++ clock ++ "()-before;" ++
    "$262.agent.report(" ++ msg ++ ");$262.agent.report(unpark);$262.agent." ++ release ++
    "();});`);$262.agent.safeBroadcastAsync(" ++ view ++ ",RUNNING,1" ++ suf ++
    ").then(async agentCount=>{assert.sameValue(agentCount,1" ++ suf ++ ",'count');" ++ op ++
    "const lapse=await $262.agent.getReportAsync();assert(lapse" ++ testOp ++ expect ++
    ",'wait');const result=await $262.agent.getReportAsync();assert.sameValue(result,'" ++
    status ++ "','status');assert.sameValue(Atomics.notify(" ++ view ++ ",0)," ++ count ++
    ",'count');}).then($DONE," ++ finish ++ ");"

def large (op : String) := program op "i64a" "BigInt64Array" "n"
def p : Program := ⟨.cells,some .add,AsyncAtomicExpiry.expired,0⟩

example : check p = true := by kernel_rfl
example : branch atLimit (status p.op .asleep) = .passed := by kernel_rfl
example : branch atLimit (status p.op .beforeWait) = .wrongStatus := by kernel_rfl
example : branch tooSoon (status p.op .asleep) = .tooShort := by kernel_rfl
example : branch tooSoon (status p.op .beforeWait) = .tooShort := by kernel_rfl
example : branch atLimit (status (some .band) .beforeWait) = .passed := by kernel_rfl
example : result (some .sub) = -1 := by kernel_rfl
example : result (some .store) = 10 := by kernel_rfl
example : Mutation.store.answer = 10 := by kernel_rfl
example : Mutation.compare.answer = 0 := by kernel_rfl
example : atLimit.lapse = some true := lower_edge.2
example : tooSoon.lapse = some false := short_edge.2
example : Mutation.compare.arguments .words = [.word "0n",.comma,.word "1n"] := by kernel_rfl
#guard test (program "") == true
#guard test (program "Atomics.add(i32a,0,1);") true == true
#guard test (program "Atomics.and(i32a,0,1);") == true
#guard test (program "Atomics.sub(i32a,0,1);") == true
#guard test (program "Atomics.store(i32a,0,0b1010);") == true
#guard test (large "Atomics.store(i64a,0,0b1010n);") true == true
#guard test (large "Atomics.compareExchange(i64a,0,0n,1n);") == true
#guard test (large "Atomics.exchange(i64a,0,1n);") == true
#guard test (large "Atomics.or(i64a,0,1n);") == true
#guard test (large "Atomics.xor(i64a,0,1n);") == true
#guard test (large "Atomics.compareExchange(i64a,0,1n,0n);") == false
#guard test (large "Atomics.store(i64a,0,0b1010);") == false
#guard test (large "Atomics.store(i64a,0,0b1010n0);") == false
#guard test (large "Atomics.xor(i64a,0,1);") == false
#guard test (program "Atomics.and(i32a,1,1);") == false
#guard test (program "Atomics.exchange(i32a,0,0);") == false
#guard test (program "Atomics.store(i32a,0,0b10101);") == false
#guard test (program "Atomics.notify(i32a,0);") == false
#guard test (program "Atomics.add(i32a,0,1);Atomics.sub(i32a,0,1);") == false
#guard test (program (count := "1")) == false
#guard test (program (cap := "2")) == false
#guard test (program (clock := "now")) == false
#guard test (program (delay := "0")) == false
#guard test (program (expect := "0")) == false
#guard test (program (testOp := "> =")) == false
#guard test (program (status := "not-equal")) == false
#guard test (program (mark := "${UNKNOWN}")) == false
#guard test (program (msg := "unpark")) == false
#guard test (program (pause := "")) == false
#guard test (program (bridge := "\n")) == false
#guard test (program (arg := "1")) == false
#guard test (program (finish := "ignore")) == false
#guard test (program (release := "exit")) == false
#guard test (program "" ++ ";") == false


end JsProof.Test262.AsyncAtomicWake.Tests

#print axioms JsProof.Test262.AsyncAtomicWake.Clock
#print axioms JsProof.Test262.AsyncAtomicWake.Clock.valid
#print axioms JsProof.Test262.AsyncAtomicWake.Clock.delta
#print axioms JsProof.Test262.AsyncAtomicWake.limit
#print axioms JsProof.Test262.AsyncAtomicWake.Sample
#print axioms JsProof.Test262.AsyncAtomicWake.Sample.lapse
#print axioms JsProof.Test262.AsyncAtomicWake.measure
#print axioms JsProof.Test262.AsyncAtomicWake.Measured
#print axioms JsProof.Test262.AsyncAtomicWake.measure_iff
#print axioms JsProof.Test262.AsyncAtomicWake.Measured.roundtrip
#print axioms JsProof.Test262.AsyncAtomicWake.Measured.compare
#print axioms JsProof.Test262.AsyncAtomicWake.Measured.integer
#print axioms JsProof.Test262.AsyncAtomicWake.boundary
#print axioms JsProof.Test262.AsyncAtomicWake.short
#print axioms JsProof.Test262.AsyncAtomicWake.atLimit
#print axioms JsProof.Test262.AsyncAtomicWake.tooSoon
#print axioms JsProof.Test262.AsyncAtomicWake.lower_edge
#print axioms JsProof.Test262.AsyncAtomicWake.short_edge
#print axioms JsProof.Test262.AsyncAtomicWake.Mutation
#print axioms JsProof.Test262.AsyncAtomicWake.Action
#print axioms JsProof.Test262.AsyncAtomicWake.Mutation.step
#print axioms JsProof.Test262.AsyncAtomicWake.Mutation.answer
#print axioms JsProof.Test262.AsyncAtomicWake.Mutation.value
#print axioms JsProof.Test262.AsyncAtomicWake.Mutation.entry
#print axioms JsProof.Test262.AsyncAtomicWake.Mutation.checked
#print axioms JsProof.Test262.AsyncAtomicWake.Mutation.access
#print axioms JsProof.Test262.AsyncAtomicWake.writes
#print axioms JsProof.Test262.AsyncAtomicWake.result
#print axioms JsProof.Test262.AsyncAtomicWake.bytesAfter
#print axioms JsProof.Test262.AsyncAtomicWake.decoded
#print axioms JsProof.Test262.AsyncAtomicWake.changed_iff
#print axioms JsProof.Test262.AsyncAtomicWake.access
#print axioms JsProof.Test262.AsyncAtomicWake.Place
#print axioms JsProof.Test262.AsyncAtomicWake.observed
#print axioms JsProof.Test262.AsyncAtomicWake.mismatch
#print axioms JsProof.Test262.AsyncAtomicWake.mismatch_iff
#print axioms JsProof.Test262.AsyncAtomicWake.early
#print axioms JsProof.Test262.AsyncAtomicWake.enrols
#print axioms JsProof.Test262.AsyncAtomicWake.written
#print axioms JsProof.Test262.AsyncAtomicWake.writes_sc
#print axioms JsProof.Test262.AsyncAtomicWake.dataLog
#print axioms JsProof.Test262.AsyncAtomicWake.seen
#print axioms JsProof.Test262.AsyncAtomicWake.interpreted
#print axioms JsProof.Test262.AsyncAtomicWake.logged
#print axioms JsProof.Test262.AsyncAtomicWake.serial
#print axioms JsProof.Test262.AsyncAtomicWake.physical
#print axioms JsProof.Test262.AsyncAtomicWake.Store
#print axioms JsProof.Test262.AsyncAtomicWake.write
#print axioms JsProof.Test262.AsyncAtomicWake.Actions
#print axioms JsProof.Test262.AsyncAtomicWake.Actions.frame
#print axioms JsProof.Test262.AsyncAtomicWake.applySerial
#print axioms JsProof.Test262.AsyncAtomicWake.Actions.iff
#print axioms JsProof.Test262.AsyncAtomicWake.Actions.pending
#print axioms JsProof.Test262.AsyncAtomicWake.changed
#print axioms JsProof.Test262.AsyncAtomicWake.fresh
#print axioms JsProof.Test262.AsyncAtomicWake.populated
#print axioms JsProof.Test262.AsyncAtomicWake.status
#print axioms JsProof.Test262.AsyncAtomicWake.timeout_iff
#print axioms JsProof.Test262.AsyncAtomicWake.published
#print axioms JsProof.Test262.AsyncAtomicWake.submit
#print axioms JsProof.Test262.AsyncAtomicWake.issue
#print axioms JsProof.Test262.AsyncAtomicWake.Wait
#print axioms JsProof.Test262.AsyncAtomicWake.Follows
#print axioms JsProof.Test262.AsyncAtomicWake.issue.submit
#print axioms JsProof.Test262.AsyncAtomicWake.follow
#print axioms JsProof.Test262.AsyncAtomicWake.Follows.notify
#print axioms JsProof.Test262.AsyncAtomicWake.issue.read
#print axioms JsProof.Test262.AsyncAtomicWake.Wait.answer
#print axioms JsProof.Test262.AsyncAtomicWake.Wait.delivery
#print axioms JsProof.Test262.AsyncAtomicWake.Wait.nonSpurious
#print axioms JsProof.Test262.AsyncAtomicWake.pendingObject
#print axioms JsProof.Test262.AsyncAtomicWake.immediateObject
#print axioms JsProof.Test262.AsyncAtomicWake.Resumed
#print axioms JsProof.Test262.AsyncAtomicWake.resumed
#print axioms JsProof.Test262.AsyncAtomicWake.reports
#print axioms JsProof.Test262.AsyncAtomicWake.Worker
#print axioms JsProof.Test262.AsyncAtomicWake.worker
#print axioms JsProof.Test262.AsyncAtomicWake.Branch
#print axioms JsProof.Test262.AsyncAtomicWake.Branch.second
#print axioms JsProof.Test262.AsyncAtomicWake.Branch.outcome
#print axioms JsProof.Test262.AsyncAtomicWake.called
#print axioms JsProof.Test262.AsyncAtomicWake.saved
#print axioms JsProof.Test262.AsyncAtomicWake.flags
#print axioms JsProof.Test262.AsyncAtomicWake.Event
#print axioms JsProof.Test262.AsyncAtomicWake.attempt
#print axioms JsProof.Test262.AsyncAtomicWake.retry
#print axioms JsProof.Test262.AsyncAtomicWake.traffic
#print axioms JsProof.Test262.AsyncAtomicWake.finish
#print axioms JsProof.Test262.AsyncAtomicWake.sent
#print axioms JsProof.Test262.AsyncAtomicWake.delivered
#print axioms JsProof.Test262.AsyncAtomicWake.Parent
#print axioms JsProof.Test262.AsyncAtomicWake.parent
#print axioms JsProof.Test262.AsyncAtomicWake.loaded
#print axioms JsProof.Test262.AsyncAtomicWake.counterReads
#print axioms JsProof.Test262.AsyncAtomicWake.order
#print axioms JsProof.Test262.AsyncAtomicWake.merged
#print axioms JsProof.Test262.AsyncAtomicWake.Causal
#print axioms JsProof.Test262.AsyncAtomicWake.causal
#print axioms JsProof.Test262.AsyncAtomicWake.Program
#print axioms JsProof.Test262.AsyncAtomicWake.decideRoute
#print axioms JsProof.Test262.AsyncAtomicWake.branch
#print axioms JsProof.Test262.AsyncAtomicWake.branch_iff
#print axioms JsProof.Test262.AsyncAtomicWake.classify
#print axioms JsProof.Test262.AsyncAtomicWake.Observed
#print axioms JsProof.Test262.AsyncAtomicWake.run
#print axioms JsProof.Test262.AsyncAtomicWake.Runs
#print axioms JsProof.Test262.AsyncAtomicWake.run_iff
#print axioms JsProof.Test262.AsyncAtomicWake.Runs.success_iff
#print axioms JsProof.Test262.AsyncAtomicWake.Observed.exact
#print axioms JsProof.Test262.AsyncAtomicWake.Runs.passes
#print axioms JsProof.Test262.AsyncAtomicWake.Runs.tooShort
#print axioms JsProof.Test262.AsyncAtomicWake.Runs.changedFirst
#print axioms JsProof.Test262.AsyncAtomicWake.Runs.allSchedules
#print axioms JsProof.Test262.AsyncAtomicWake.Runs.race
#print axioms JsProof.Test262.AsyncAtomicWake.Runs.interruption
#print axioms JsProof.Test262.AsyncAtomicWake.part
#print axioms JsProof.Test262.AsyncAtomicWake.binary_ten
#print axioms JsProof.Test262.AsyncAtomicWake.Scanner.ordinary
#print axioms JsProof.Test262.AsyncAtomicWake.Scanner.scan
#print axioms JsProof.Test262.AsyncAtomicWake.Scanner.Scanned
#print axioms JsProof.Test262.AsyncAtomicWake.Scanner.scan_sound
#print axioms JsProof.Test262.AsyncAtomicWake.lex
#print axioms JsProof.Test262.AsyncAtomicWake.scanned
#print axioms JsProof.Test262.AsyncAtomicWake.startup
#print axioms JsProof.Test262.AsyncAtomicWake.inspect
#print axioms JsProof.Test262.AsyncAtomicWake.verify
#print axioms JsProof.Test262.AsyncAtomicWake.operation
#print axioms JsProof.Test262.AsyncAtomicWake.Mutation.arguments
#print axioms JsProof.Test262.AsyncAtomicWake.changeAtZero
#print axioms JsProof.Test262.AsyncAtomicWake.obtainReport
#print axioms JsProof.Test262.AsyncAtomicWake.comparisons
#print axioms JsProof.Test262.AsyncAtomicWake.continuation
#print axioms JsProof.Test262.AsyncAtomicWake.linked
#print axioms JsProof.Test262.AsyncAtomicWake.readProgram
#print axioms JsProof.Test262.AsyncAtomicWake.parse
#print axioms JsProof.Test262.AsyncAtomicWake.consumed
#print axioms JsProof.Test262.AsyncAtomicWake.Spawned
#print axioms JsProof.Test262.AsyncAtomicWake.generated
#print axioms JsProof.Test262.AsyncAtomicWake.succeeds
#print axioms JsProof.Test262.AsyncAtomicWake.check
#print axioms JsProof.Test262.AsyncAtomicWake.Effects
#print axioms JsProof.Test262.AsyncAtomicWake.succeeds_iff
#print axioms JsProof.Test262.AsyncAtomicWake.check_iff
#print axioms JsProof.Test262.AsyncAtomicWake.Pass
#print axioms JsProof.Test262.AsyncAtomicWake.pass_both
#print axioms JsProof.Test262.AsyncAtomicWake.pass_sloppy
#print axioms JsProof.Test262.AsyncAtomicWake.pass_strict
#print axioms JsProof.Test262.AsyncAtomicWake.replay
#print axioms JsProof.Test262.AsyncAtomicWake.Pass.classifies
#print axioms JsProof.Test262.AsyncAtomicWake.Pass.counterexamples
