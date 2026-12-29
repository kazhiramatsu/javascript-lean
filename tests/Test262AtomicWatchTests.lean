import Test262AtomicWatch
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicWatch.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p





def agent := "$262.agent."
def list := "const WAIT_INDEX=0;const WAIT_FAKE=1;const RUNNING=2;const NOTIFY_INDEX=3;const NUMAGENT=3;" ++
  "const TIMEOUT_AGENT_MESSAGES=2;const BUFFER_SIZE=4;const TIMEOUT=" ++ agent ++ "timeouts.long;"
def array := "const i32a=new Int32Array(new SharedArrayBuffer(Int32Array.BYTES_PER_ELEMENT*BUFFER_SIZE));"
def child := agent ++ "start(`" ++ agent ++ "receiveBroadcast(function(sab){" ++
  "const i32a=new Int32Array(sab);Atomics.add(i32a,$" ++ "{RUNNING},1);"
def endChild := agent ++ "leaving();});`);"
def waitA := child ++ agent ++ "report('A '+Atomics.wait(i32a,$" ++ "{WAIT_INDEX},0));" ++ endChild
def waitB := child ++ agent ++ "report('B '+Atomics.wait(i32a,$" ++ "{WAIT_FAKE},0,$" ++ "{TIMEOUT}));" ++
  "const result=Atomics.load(i32a,$" ++ "{NOTIFY_INDEX})===1\n?'timeout after Atomics.notify':'timeout before Atomics.notify';" ++
  agent ++ "report('W '+result);" ++ endChild
def loop := "for(var i=0;i<NUMAGENT;i++){"
def parent := agent ++ "safeBroadcast(i32a);" ++ agent ++ "waitUntil(i32a,RUNNING,NUMAGENT+1);" ++
  agent ++ "tryYield();assert.sameValue(Atomics.notify(i32a,WAIT_INDEX),NUMAGENT,'n');" ++
  "Atomics.store(i32a,NOTIFY_INDEX,1);const reports=[];" ++
  "for(var i=0;i<NUMAGENT+TIMEOUT_AGENT_MESSAGES;i++){reports.push(" ++ agent ++ "getReport());}" ++
  "reports.sort();" ++ loop ++ "assert.sameValue(reports[i],'A ok','a');}" ++
  "assert.sameValue(reports[NUMAGENT],'B timed-out','b');" ++
  "assert.sameValue(reports[NUMAGENT+1],'W timeout after Atomics.notify','w');"
def children := loop ++ waitA ++ "}" ++ waitB
def cells := list ++ children ++ array ++ parent
def array64 := "const i64a=new BigInt64Array(new SharedArrayBuffer(BigInt64Array.BYTES_PER_ELEMENT*BUFFER_SIZE));"
def child64 := agent ++ "start(`" ++ agent ++ "receiveBroadcast(function(sab){" ++
  "const i64a=new BigInt64Array(sab);Atomics.add(i64a,$" ++ "{RUNNING},1n);"

def waitA64 := child64 ++ agent ++ "report('A '+Atomics.wait(i64a,$" ++ "{WAIT_INDEX},0n));" ++ endChild
def waitB64 := child64 ++ agent ++ "report('B '+Atomics.wait(i64a,$" ++ "{WAIT_FAKE},0n,$" ++ "{TIMEOUT}));" ++
  "const result=Atomics.load(i64a,$" ++ "{NOTIFY_INDEX})===1n\n?'timeout after Atomics.notify':'timeout before Atomics.notify';" ++
  agent ++ "report('W '+result);" ++ endChild

def parent64 := agent ++ "safeBroadcast(i64a);" ++ agent ++ "waitUntil(i64a,RUNNING,BigInt(NUMAGENT+1));" ++
  agent ++ "tryYield();assert.sameValue(Atomics.notify(i64a,WAIT_INDEX),NUMAGENT,'n');" ++
  "Atomics.store(i64a,NOTIFY_INDEX,1n);const reports=[];" ++
  "for(var i=0;i<NUMAGENT+TIMEOUT_AGENT_MESSAGES;i++){reports.push(" ++ agent ++ "getReport());}" ++
  "reports.sort();" ++ loop ++ "assert.sameValue(reports[i],'A ok','a');}" ++
  "assert.sameValue(reports[NUMAGENT],'B timed-out','b');" ++
  "assert.sameValue(reports[NUMAGENT+1],'W timeout after Atomics.notify','w');"
def children64 := loop ++ waitA64 ++ "}" ++ waitB64

def words := list ++ array64 ++ children64 ++ parent64

#guard test cells
#guard test words true
#guard !test (cells ++ "x();")
#guard !test (cells.replace "WAIT_INDEX=0" "WAIT_INDEX=1")
#guard !test (words.replace "WAIT_FAKE=1" "WAIT_FAKE=0")
#guard !test (cells.replace "RUNNING=2" "RUNNING=0")
#guard !test (words.replace "NOTIFY_INDEX=3" "NOTIFY_INDEX=2")
#guard !test (cells.replace "NUMAGENT=3" "NUMAGENT=2")
#guard !test (cells.replace "AGENT_MESSAGES=2" "AGENT_MESSAGES=1")
#guard !test (words.replace "BUFFER_SIZE=4" "BUFFER_SIZE=3")
#guard !test (words.replace "timeouts.long" "timeouts.small")
#guard !test (words.replace "BigInt(NUMAGENT+1)" "BigInt(NUMAGENT)+1")
#guard !test (words.replace "===1n" "===1")
#guard !test (cells.replace "===1" "===1n")
#guard !test (cells.replace "===1" "==1")
#guard !test (words.replace "{WAIT_INDEX}" "{WAIT_FAKE}")
#guard !test (cells.replace "{WAIT_FAKE}" "{WAIT_INDEX}")
#guard !test (cells.replace "{TIMEOUT}" "{RUNNING}")
#guard !test (cells.replace "report('B '" "report('A '")
#guard !test (words.replace "{NOTIFY_INDEX}" "{RUNNING}")
#guard !test (words.replace "NOTIFY_INDEX,1n" "NOTIFY_INDEX,1")
#guard !test (cells.replace "NUMAGENT+TIMEOUT_AGENT_MESSAGES" "NUMAGENT")
#guard !test (words.replace "reports.sort();" "")
#guard !test (words.replace "reports[i]" "reports[1]")
#guard !test (cells.replace "reports[NUMAGENT+1]" "reports[NUMAGENT]")
#guard !test (cells.replace "'A ok'" "'A timed-out'")
#guard !test (words.replace "'B timed-out'" "'B ok'")
#guard !test (cells.replace "W timeout after" "W timeout before")
#guard !test (cells.replace "timeout before" "timeout after")
#guard !test (cells.replace "});`" "});x();`")
#guard !test (cells.replace "i++" "i\n++")
#guard !test (words.replace "report('W '+result)" "report(result)")
#guard !test (cells.replace "'W '+" "'A '+")
#guard !test (words.replace "Int64Array(sab)" "Int64Array()")
#guard !test (cells.replace "{WAIT_INDEX},0)" "{WAIT_INDEX},0,1000)")
#guard !test (words.replace "load(i64a" "store(i64a")

example : test cells true = true := by kernel_rfl
example : test words = true := by kernel_rfl
example : run false ⟨false,reports 3 false⟩ = none := by kernel_rfl
example : compare (reports 3 true) (reports 3 true) = true := by kernel_rfl
example : compare (reports 3 false) (reports 3 true) = false := by kernel_rfl
example : (result (allWait .expired .seen) []).verdict = .returned := by kernel_rfl
example : (result (allWait .parked .gap) []).verdict = .wrongText := by kernel_rfl
example : (result absent []).verdict = .wrongCount 0 3 := by kernel_rfl
example : ¬ Valid (allWait .parked .prior) := by intro v; have h := v.prior rfl; cases h
example : ¬ Valid ⟨[0],[1,2],.expired,.seen⟩ := by intro v; have h := v.reached rfl; cases h
example : Published (allWait .parked .seen) [success,other,success,success,label true] :=
  ⟨[0],[1,2],[],.refl _,(by intro h; cases h),rfl⟩


end JsProof.Test262.AtomicWatch.Tests

#print axioms JsProof.Test262.AtomicWatch.view
#print axioms JsProof.Test262.AtomicWatch.width
#print axioms JsProof.Test262.AtomicWatch.span
#print axioms JsProof.Test262.AtomicWatch.notice
#print axioms JsProof.Test262.AtomicWatch.indexed
#print axioms JsProof.Test262.AtomicWatch.distinct
#print axioms JsProof.Test262.AtomicWatch.apart
#print axioms JsProof.Test262.AtomicWatch.cells
#print axioms JsProof.Test262.AtomicWatch.ready
#print axioms JsProof.Test262.AtomicWatch.counted
#print axioms JsProof.Test262.AtomicWatch.During
#print axioms JsProof.Test262.AtomicWatch.Position
#print axioms JsProof.Test262.AtomicWatch.Plan
#print axioms JsProof.Test262.AtomicWatch.Valid
#print axioms JsProof.Test262.AtomicWatch.Plan.stores
#print axioms JsProof.Test262.AtomicWatch.Plan.observes
#print axioms JsProof.Test262.AtomicWatch.Valid.count
#print axioms JsProof.Test262.AtomicWatch.Valid.observed
#print axioms JsProof.Test262.AtomicWatch.stored
#print axioms JsProof.Test262.AtomicWatch.typed
#print axioms JsProof.Test262.AtomicWatch.probed
#print axioms JsProof.Test262.AtomicWatch.equality
#print axioms JsProof.Test262.AtomicWatch.markerLog
#print axioms JsProof.Test262.AtomicWatch.marker_order
#print axioms JsProof.Test262.AtomicWatch.stateAfter
#print axioms JsProof.Test262.AtomicWatch.marker
#print axioms JsProof.Test262.AtomicWatch.preserved
#print axioms JsProof.Test262.AtomicWatch.During.before
#print axioms JsProof.Test262.AtomicWatch.During.parkedAt
#print axioms JsProof.Test262.AtomicWatch.During.beforeExpiry
#print axioms JsProof.Test262.AtomicWatch.During.after
#print axioms JsProof.Test262.AtomicWatch.During.afterExpiry
#print axioms JsProof.Test262.AtomicWatch.visits
#print axioms JsProof.Test262.AtomicWatch.cut
#print axioms JsProof.Test262.AtomicWatch.signal
#print axioms JsProof.Test262.AtomicWatch.waiting
#print axioms JsProof.Test262.AtomicWatch.Delivery
#print axioms JsProof.Test262.AtomicWatch.start
#print axioms JsProof.Test262.AtomicWatch.success
#print axioms JsProof.Test262.AtomicWatch.other
#print axioms JsProof.Test262.AtomicWatch.label
#print axioms JsProof.Test262.AtomicWatch.reports
#print axioms JsProof.Test262.AtomicWatch.Plan.canonical
#print axioms JsProof.Test262.AtomicWatch.group
#print axioms JsProof.Test262.AtomicWatch.Published
#print axioms JsProof.Test262.AtomicWatch.canonical
#print axioms JsProof.Test262.AtomicWatch.group_size
#print axioms JsProof.Test262.AtomicWatch.central
#print axioms JsProof.Test262.AtomicWatch.Published.order
#print axioms JsProof.Test262.AtomicWatch.Published.count
#print axioms JsProof.Test262.AtomicWatch.partial_count
#print axioms JsProof.Test262.AtomicWatch.message_bound
#print axioms JsProof.Test262.AtomicWatch.pushes
#print axioms JsProof.Test262.AtomicWatch.sorted
#print axioms JsProof.Test262.AtomicWatch.Seen
#print axioms JsProof.Test262.AtomicWatch.seen
#print axioms JsProof.Test262.AtomicWatch.label_exact
#print axioms JsProof.Test262.AtomicWatch.earlier
#print axioms JsProof.Test262.AtomicWatch.compare
#print axioms JsProof.Test262.AtomicWatch.comparison
#print axioms JsProof.Test262.AtomicWatch.waiters
#print axioms JsProof.Test262.AtomicWatch.Memory
#print axioms JsProof.Test262.AtomicWatch.memory
#print axioms JsProof.Test262.AtomicWatch.Complete
#print axioms JsProof.Test262.AtomicWatch.complete
#print axioms JsProof.Test262.AtomicWatch.Program
#print axioms JsProof.Test262.AtomicWatch.result
#print axioms JsProof.Test262.AtomicWatch.Readback
#print axioms JsProof.Test262.AtomicWatch.store_iff
#print axioms JsProof.Test262.AtomicWatch.classify
#print axioms JsProof.Test262.AtomicWatch.run
#print axioms JsProof.Test262.AtomicWatch.Runs
#print axioms JsProof.Test262.AtomicWatch.run_iff
#print axioms JsProof.Test262.AtomicWatch.Witness
#print axioms JsProof.Test262.AtomicWatch.Runs.witness
#print axioms JsProof.Test262.AtomicWatch.Runs.passes
#print axioms JsProof.Test262.AtomicWatch.allWait
#print axioms JsProof.Test262.AtomicWatch.absent
#print axioms JsProof.Test262.AtomicWatch.inbox
#print axioms JsProof.Test262.AtomicWatch.allValid
#print axioms JsProof.Test262.AtomicWatch.absentValid
#print axioms JsProof.Test262.AtomicWatch.Runs.yes
#print axioms JsProof.Test262.AtomicWatch.Runs.markerRace
#print axioms JsProof.Test262.AtomicWatch.Runs.alreadyRead
#print axioms JsProof.Test262.AtomicWatch.Runs.missed
#print axioms JsProof.Test262.AtomicWatch.lex
#print axioms JsProof.Test262.AtomicWatch.field
#print axioms JsProof.Test262.AtomicWatch.timeout_rendered
#print axioms JsProof.Test262.AtomicWatch.part
#print axioms JsProof.Test262.AtomicWatch.scan
#print axioms JsProof.Test262.AtomicWatch.Scanned
#print axioms JsProof.Test262.AtomicWatch.scanned
#print axioms JsProof.Test262.AtomicWatch.markRead
#print axioms JsProof.Test262.AtomicWatch.worker
#print axioms JsProof.Test262.AtomicWatch.child
#print axioms JsProof.Test262.AtomicWatch.Generated
#print axioms JsProof.Test262.AtomicWatch.generated
#print axioms JsProof.Test262.AtomicWatch.launch
#print axioms JsProof.Test262.AtomicWatch.Started
#print axioms JsProof.Test262.AtomicWatch.started
#print axioms JsProof.Test262.AtomicWatch.setup
#print axioms JsProof.Test262.AtomicWatch.allocation
#print axioms JsProof.Test262.AtomicWatch.identify
#print axioms JsProof.Test262.AtomicWatch.goal
#print axioms JsProof.Test262.AtomicWatch.broadcast
#print axioms JsProof.Test262.AtomicWatch.collect
#print axioms JsProof.Test262.AtomicWatch.assertion
#print axioms JsProof.Test262.AtomicWatch.checks
#print axioms JsProof.Test262.AtomicWatch.parse
#print axioms JsProof.Test262.AtomicWatch.Spawned
#print axioms JsProof.Test262.AtomicWatch.consumed
#print axioms JsProof.Test262.AtomicWatch.succeeds
#print axioms JsProof.Test262.AtomicWatch.check
#print axioms JsProof.Test262.AtomicWatch.Effects
#print axioms JsProof.Test262.AtomicWatch.succeeds_iff
#print axioms JsProof.Test262.AtomicWatch.check_iff
#print axioms JsProof.Test262.AtomicWatch.Diagnostic2023
#print axioms JsProof.Test262.AtomicWatch.pass_both
#print axioms JsProof.Test262.AtomicWatch.pass_sloppy
#print axioms JsProof.Test262.AtomicWatch.pass_strict
#print axioms JsProof.Test262.AtomicWatch.replay
#print axioms JsProof.Test262.AtomicWatch.Diagnostic2023.alternatives
