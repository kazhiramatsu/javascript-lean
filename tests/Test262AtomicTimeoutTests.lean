import Test262AtomicTimeout
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicTimeout.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p




def agent := "$262.agent."
def running := "const RUNNING=1;"
def due := "const TIMEOUT=$262.agent.timeouts.long;"
def headWorker := agent ++ "start(`" ++ agent ++ "receiveBroadcast(function(sab){" ++
    "const i32a=new Int32Array(sab);Atomics.add(i32a,$" ++ "{RUNNING},1);"
def endWorker := agent ++ "leaving();})"
def workerCode (cell ender : String) := headWorker ++ agent ++
    "report(Atomics.wait(i32a," ++ cell ++ ",0,$" ++ "{TIMEOUT}));" ++ endWorker ++ ender ++ "`);"
def allocate (len n : String) := "const i32a=new Int32Array(new SharedArrayBuffer(Int32Array.BYTES_PER_ELEMENT*" ++
    len ++ "));" ++ agent ++ "safeBroadcast(i32a);" ++ agent ++ "waitUntil(i32a,RUNNING," ++ n ++ ");" ++ agent ++ "tryYield();"
def pulse (cell n check : String) := "assert.sameValue(Atomics.notify(i32a," ++ cell ++ "," ++ n ++ ")," ++ check ++ ",'count');"
def nap := agent ++ "trySleep(TIMEOUT);"
def direct (s : String) := "assert.sameValue(" ++ agent ++ "getReport(),'" ++ s ++ "','report');"
def unit (arg wait : String) := running ++ due ++ workerCode "0" ";" ++ allocate "4" "1" ++ pulse "0" arg "0" ++ wait ++ direct "timed-out"
def loop := "for(var i=0;i<NUMAGENT;i++){"
def many (n cell ender : String) := "const WAIT_INDEX=0;" ++ running ++ "const NOTIFYCOUNT=" ++ n ++ ";" ++
    "const NUMAGENT=3;const BUFFER_SIZE=4;" ++ due ++ loop ++ workerCode ("$" ++ "{WAIT_INDEX}") ender ++
    "}" ++ allocate "BUFFER_SIZE" "NUMAGENT" ++ pulse cell "NOTIFYCOUNT" "NOTIFYCOUNT" ++ nap
def batch := many "0" "WAIT_INDEX" ";" ++ loop ++ direct "timed-out" ++ "}"
def ordered (n ender : String) := many n "0" ender ++ "const reports=[];" ++ loop ++
    "reports.push(" ++ agent ++ "getReport());}reports.sort();" ++
    "for(var i=0;i<NOTIFYCOUNT;i++){assert.sameValue(reports[i],'ok','first');}" ++
    "for(var i=NOTIFYCOUNT;i<NUMAGENT;i++){assert.sameValue(reports[i],'timed-out','next');}"
def single := unit "-1" ""
def nan := unit "NaN" nap
def positive := ordered "1" ";"
def pair := ordered "2" ""

#guard test single
#guard test nan true
#guard test batch
#guard test positive true
#guard test pair
#guard test (ordered "2" ";")
#guard !test (unit "-1" nap)
#guard !test (unit "-2" "")
#guard !test (unit "0" nap)
#guard !test (unit "NaN" "")
#guard !test (single.replace "),0,'count'" "),1,'count'")
#guard !test (nan.replace "TIMEOUT=$262.agent.timeouts.long" "TIMEOUT=0")
#guard !test (nan.replace "getReport()" "getReport(0)")
#guard !test (batch.replace "RUNNING=1" "RUNNING=2")
#guard !test (batch.replace "WAIT_INDEX=0" "WAIT_INDEX=1")
#guard !test (batch.replace "NUMAGENT=3" "NUMAGENT=2")
#guard !test (batch.replace "BUFFER_SIZE=4" "BUFFER_SIZE=3")
#guard !test (batch.replace "NOTIFYCOUNT=0" "NOTIFYCOUNT=1")
#guard !test (batch.replace "WAIT_INDEX,NOTIFYCOUNT" "RUNNING,NOTIFYCOUNT")
#guard !test (batch.replace "timed-out" "ok")
#guard !test (batch.replace "i++" "i\n++")
#guard !test (batch ++ "x();")
#guard !test (pair.replace "leaving();" "leaving();x();")
#guard !test (pair.replace "i32a,0,NOTIFYCOUNT" "i32a,0,1")
#guard !test (pair.replace "reports.sort();" "")
#guard !test (pair.replace "reports.push(" "reports.unshift(")
#guard !test (positive.replace "i<NOTIFYCOUNT" "i<NUMAGENT")
#guard !test (positive.replace "i=NOTIFYCOUNT" "i=0")
#guard !test (pair.replace "reports[i]" "reports[0]")
#guard !test (pair.replace "'ok'" "'timed-out'")
#guard !test (pair.replace "'timed-out'" "'ok'")
#guard !test (pair.replace "{TIMEOUT}" "{RUNNING}")
#guard !test (pair.replace "{RUNNING}" "{TIMEOUT}")
#guard !test (pair.replace "Atomics.add" "Atomics.store")
#guard !test (pair.replace "Atomics.wait" "Atomics.waitAsync")
#guard !test (pair.replace "Int32Array(sab)" "Uint32Array(sab)")
#guard !test (pair.replace "})`" "})x();`")
#guard !test (ordered "3" ";")
#guard !test (ordered "0" ";")
#guard !test (ordered "2" ";;")

open GeneratorMeta (ascii)
example : test positive = true := by kernel_rfl
example : test pair true = true := by kernel_rfl
example : test nan = true := by kernel_rfl
example : run true ⟨.one,1,[ascii "ok",ascii "ok",ascii "timed-out"]⟩ = none := by kernel_rfl
example : hits Kind.two.count [1] = 1 := by kernel_rfl
example : winners Kind.two.count [1,2,0] = [1,2] := by kernel_rfl
example : rest Kind.one.count [2,0] = [0] := by kernel_rfl
example : primary .two Kind.two.missed = [ascii "timed-out",ascii "timed-out",ascii "timed-out"] := by kernel_rfl
example : (outcome .one Kind.one.already []).verdict = .wrongCount 0 1 := by kernel_rfl
example : (outcome .nan Kind.nan.missed []).verdict = .returned := by kernel_rfl
example : Interval [1,2,0] [] [1,0] [2] :=
  .expire (left := [1]) (right := [0]) (by intro h; cases h with | tail _ h => cases h) .idle
example : Admitted Kind.two.ids Kind.two.count ⟨[0,1,2],[1],[0,2],[],[]⟩ :=
  ⟨Kind.two.unique,.refl _,.arrive (.arrive (.arrive
    (.expire (left := [0]) (right := [2]) (by intro h; cases h with | tail _ h => cases h) .idle))),.idle⟩


end JsProof.Test262.AtomicTimeout.Tests

#print axioms JsProof.Test262.AtomicTimeout.Unique
#print axioms JsProof.Test262.AtomicTimeout.transfer_mem
#print axioms JsProof.Test262.AtomicTimeout.Unique.reorder
#print axioms JsProof.Test262.AtomicTimeout.Unique.separate
#print axioms JsProof.Test262.AtomicTimeout.Unique.blocking
#print axioms JsProof.Test262.AtomicTimeout.put
#print axioms JsProof.Test262.AtomicTimeout.Interval
#print axioms JsProof.Test262.AtomicTimeout.Interval.balance
#print axioms JsProof.Test262.AtomicTimeout.Interval.register
#print axioms JsProof.Test262.AtomicTimeout.Interval.empty
#print axioms JsProof.Test262.AtomicTimeout.removed
#print axioms JsProof.Test262.AtomicTimeout.times_out
#print axioms JsProof.Test262.AtomicTimeout.Trace
#print axioms JsProof.Test262.AtomicTimeout.Trace.frame
#print axioms JsProof.Test262.AtomicTimeout.Interval.realize
#print axioms JsProof.Test262.AtomicTimeout.hits
#print axioms JsProof.Test262.AtomicTimeout.winners
#print axioms JsProof.Test262.AtomicTimeout.rest
#print axioms JsProof.Test262.AtomicTimeout.partition
#print axioms JsProof.Test262.AtomicTimeout.selected
#print axioms JsProof.Test262.AtomicTimeout.Pulse
#print axioms JsProof.Test262.AtomicTimeout.pulse
#print axioms JsProof.Test262.AtomicTimeout.Pulse.resumes
#print axioms JsProof.Test262.AtomicTimeout.Unique.left
#print axioms JsProof.Test262.AtomicTimeout.Unique.right
#print axioms JsProof.Test262.AtomicTimeout.Schedule
#print axioms JsProof.Test262.AtomicTimeout.Admitted
#print axioms JsProof.Test262.AtomicTimeout.Admitted.atCut
#print axioms JsProof.Test262.AtomicTimeout.Admitted.fresh
#print axioms JsProof.Test262.AtomicTimeout.Admitted.outcomes
#print axioms JsProof.Test262.AtomicTimeout.Admitted.total
#print axioms JsProof.Test262.AtomicTimeout.Admitted.timeouts
#print axioms JsProof.Test262.AtomicTimeout.Ordered
#print axioms JsProof.Test262.AtomicTimeout.Admitted.realized
#print axioms JsProof.Test262.AtomicTimeout.lost_update
#print axioms JsProof.Test262.AtomicTimeout.Kind
#print axioms JsProof.Test262.AtomicTimeout.Kind.layout
#print axioms JsProof.Test262.AtomicTimeout.Kind.ids
#print axioms JsProof.Test262.AtomicTimeout.Kind.amount
#print axioms JsProof.Test262.AtomicTimeout.Kind.arg
#print axioms JsProof.Test262.AtomicTimeout.Kind.count
#print axioms JsProof.Test262.AtomicTimeout.Kind.sorted
#print axioms JsProof.Test262.AtomicTimeout.Kind.sleeps
#print axioms JsProof.Test262.AtomicTimeout.Kind.normalized
#print axioms JsProof.Test262.AtomicTimeout.Kind.bounds
#print axioms JsProof.Test262.AtomicTimeout.Kind.unique
#print axioms JsProof.Test262.AtomicTimeout.clamp_long
#print axioms JsProof.Test262.AtomicTimeout.Kind.addresses
#print axioms JsProof.Test262.AtomicTimeout.memory
#print axioms JsProof.Test262.AtomicTimeout.possible
#print axioms JsProof.Test262.AtomicTimeout.enough
#print axioms JsProof.Test262.AtomicTimeout.Interval.late
#print axioms JsProof.Test262.AtomicTimeout.Kind.full
#print axioms JsProof.Test262.AtomicTimeout.Kind.missed
#print axioms JsProof.Test262.AtomicTimeout.Kind.already
#print axioms JsProof.Test262.AtomicTimeout.full
#print axioms JsProof.Test262.AtomicTimeout.missed
#print axioms JsProof.Test262.AtomicTimeout.already
#print axioms JsProof.Test262.AtomicTimeout.Emission
#print axioms JsProof.Test262.AtomicTimeout.emitted
#print axioms JsProof.Test262.AtomicTimeout.pattern
#print axioms JsProof.Test262.AtomicTimeout.expected
#print axioms JsProof.Test262.AtomicTimeout.map_id
#print axioms JsProof.Test262.AtomicTimeout.map_value
#print axioms JsProof.Test262.AtomicTimeout.accounted
#print axioms JsProof.Test262.AtomicTimeout.size
#print axioms JsProof.Test262.AtomicTimeout.default_sort
#print axioms JsProof.Test262.AtomicTimeout.only
#print axioms JsProof.Test262.AtomicTimeout.uniform
#print axioms JsProof.Test262.AtomicTimeout.unsorted
#print axioms JsProof.Test262.AtomicTimeout.Seen
#print axioms JsProof.Test262.AtomicTimeout.seen_iff
#print axioms JsProof.Test262.AtomicTimeout.Program
#print axioms JsProof.Test262.AtomicTimeout.Observed
#print axioms JsProof.Test262.AtomicTimeout.outcome
#print axioms JsProof.Test262.AtomicTimeout.classify
#print axioms JsProof.Test262.AtomicTimeout.Witness
#print axioms JsProof.Test262.AtomicTimeout.Runs
#print axioms JsProof.Test262.AtomicTimeout.Runs.witness
#print axioms JsProof.Test262.AtomicTimeout.run
#print axioms JsProof.Test262.AtomicTimeout.run_iff
#print axioms JsProof.Test262.AtomicTimeout.lex
#print axioms JsProof.Test262.AtomicTimeout.Kind.many
#print axioms JsProof.Test262.AtomicTimeout.field
#print axioms JsProof.Test262.AtomicTimeout.timeout_rendered
#print axioms JsProof.Test262.AtomicTimeout.worker
#print axioms JsProof.Test262.AtomicTimeout.child
#print axioms JsProof.Test262.AtomicTimeout.Generated
#print axioms JsProof.Test262.AtomicTimeout.generated
#print axioms JsProof.Test262.AtomicTimeout.setup
#print axioms JsProof.Test262.AtomicTimeout.launch
#print axioms JsProof.Test262.AtomicTimeout.Started
#print axioms JsProof.Test262.AtomicTimeout.started
#print axioms JsProof.Test262.AtomicTimeout.namedNan
#print axioms JsProof.Test262.AtomicTimeout.identify
#print axioms JsProof.Test262.AtomicTimeout.notice
#print axioms JsProof.Test262.AtomicTimeout.claim
#print axioms JsProof.Test262.AtomicTimeout.rangeCheck
#print axioms JsProof.Test262.AtomicTimeout.checks
#print axioms JsProof.Test262.AtomicTimeout.parse
#print axioms JsProof.Test262.AtomicTimeout.Spawned
#print axioms JsProof.Test262.AtomicTimeout.consumed
#print axioms JsProof.Test262.AtomicTimeout.succeeds
#print axioms JsProof.Test262.AtomicTimeout.check
#print axioms JsProof.Test262.AtomicTimeout.Effects
#print axioms JsProof.Test262.AtomicTimeout.succeeds_iff
#print axioms JsProof.Test262.AtomicTimeout.check_iff
#print axioms JsProof.Test262.AtomicTimeout.Diagnostic2023
#print axioms JsProof.Test262.AtomicTimeout.pass_both
#print axioms JsProof.Test262.AtomicTimeout.pass_sloppy
#print axioms JsProof.Test262.AtomicTimeout.pass_strict
#print axioms JsProof.Test262.AtomicTimeout.replay
#print axioms JsProof.Test262.AtomicTimeout.Runs.result
#print axioms JsProof.Test262.AtomicTimeout.primary
#print axioms JsProof.Test262.AtomicTimeout.Runs.success
#print axioms JsProof.Test262.AtomicTimeout.always_zero
#print axioms JsProof.Test262.AtomicTimeout.Runs.failure
#print axioms JsProof.Test262.AtomicTimeout.Runs.distinct_failures
#print axioms JsProof.Test262.AtomicTimeout.Diagnostic2023.alternatives
