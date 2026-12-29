import Test262AtomicFifo
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicFifo.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p


def loop := "for(var i=0;i<NUMAGENT;i++){"
def array (name ctor width : String) :=
  "const " ++ name ++ "=new " ++ ctor ++ "(new SharedArrayBuffer(" ++ ctor ++
    ".BYTES_PER_ELEMENT*" ++ width ++ "));"

def spinChild :=
  "$262.agent.start(`$262.agent.receiveBroadcast(function(sab){" ++
  "const i32a=new Int32Array(sab);Atomics.add(i32a,${RUNNING},1);" ++
  "while(Atomics.load(i32a,${SPIN+i})===0){/* spin */}" ++
  "$262.agent.report(${i});Atomics.wait(i32a,${WAIT_INDEX},0);" ++
  "$262.agent.report(${i});$262.agent.leaving();});`);"
def index :=
  "const NUMAGENT=3;const WAIT_INDEX=0;const SPIN=1;const RUNNING=SPIN+NUMAGENT;" ++
  "const BUFFER_SIZE=RUNNING+1;" ++ loop ++ spinChild ++ "}" ++
  array "i32a" "Int32Array" "BUFFER_SIZE" ++
  "$262.agent.safeBroadcast(i32a);$262.agent.waitUntil(i32a,RUNNING,NUMAGENT);" ++
  "var waiterlist=[];" ++ loop ++ "assert.sameValue(Atomics.store(i32a,SPIN+i,1),1," ++
  "`Atomics.store(i32a, SPIN + ${i}, 1) returns 1`);" ++
  "waiterlist.push($262.agent.getReport());$262.agent.tryYield();}" ++
  "var notified=[];" ++ loop ++ "assert.sameValue(Atomics.notify(i32a,WAIT_INDEX,1),1," ++
  "`Atomics.notify(i32a, WAIT_INDEX, 1) returns 1 (${i})`);" ++
  "notified.push($262.agent.getReport());}" ++
  "assert.sameValue(notified.join(''),waiterlist.join(''),'join\\'\\'');"

def locks (big : Bool) :=
  let v := if big then "i64a" else "i32a"
  let ctor := if big then "BigInt64Array" else "Int32Array"
  let zero := if big then "0n" else "0"
  let one := if big then "1n" else "1"
  let amount := if big then "BigInt(NUMAGENT)" else "NUMAGENT"
  let arr := array v ctor "4"
  let count := "var NUMAGENT=3;"
  (if big then "" else count) ++ "var WAIT_INDEX=0;var RUNNING=1;var LOCK_INDEX=2;" ++
    (if big then count ++ arr else "") ++ loop ++ "var agentNum=i;" ++
    "$262.agent.start(`$262.agent.receiveBroadcast(function(sab){const " ++
    v ++ "=new " ++ ctor ++ "(sab);Atomics.add(" ++ v ++ ",${RUNNING}," ++ one ++ ");" ++
    "while(Atomics.compareExchange(" ++ v ++ ",${LOCK_INDEX}," ++ zero ++ "," ++
    one ++ ")!==" ++ zero ++ ");$262.agent.report(${agentNum});" ++
    "var status=Atomics.wait(" ++ v ++ ",${WAIT_INDEX}," ++ zero ++ ");" ++
    "$262.agent.report(status);$262.agent.report(${agentNum});$262.agent.leaving();});`);}" ++
    (if big then "" else arr) ++ "$262.agent.safeBroadcast(" ++ v ++ ");" ++
    "$262.agent.waitUntil(" ++ v ++ ",RUNNING," ++ amount ++ ");const started=[];" ++
    loop ++ "$262.agent.waitUntil(" ++ v ++ ",LOCK_INDEX," ++ one ++ ");" ++
    "started.push($262.agent.getReport());$262.agent.tryYield();Atomics.store(" ++
    v ++ ",LOCK_INDEX," ++ zero ++ ");}" ++ loop ++ "var woken=0;" ++
    "while((woken=Atomics.notify(" ++ v ++ ",WAIT_INDEX,1))===0);" ++
    "assert.sameValue(woken,1,'one '+i);" ++
    "assert.sameValue($262.agent.getReport(),'ok','status '+i);" ++
    "assert.sameValue($262.agent.getReport(),started[i],'worker `['+i+']`');}"

#guard test index
#guard test index true
#guard test (locks true)
#guard test (locks false) true
#guard !test (index.replace "NUMAGENT=3" "NUMAGENT=4")
#guard !test (index.replace "SPIN=1" "SPIN=0")
#guard !test (index.replace "${SPIN+i}" "${i}")
#guard !test (index.replace "i++" "i\n++")
#guard !test (index.replace "${i}" "${MISSING}")
#guard !test (index.replace "notified.join('')" "notified.join(',')")
#guard !test (index.replace "waiterlist.join" "notified.join")
#guard !test (index.replace "WAIT_INDEX,1),1" "WAIT_INDEX,1),0")
#guard !test (index.replace "SPIN+i,1),1" "SPIN+i,1),2")
#guard !test (index.replace "$262.agent.tryYield();" "")
#guard !test (index.replace "report(${i})" "report(1)")
#guard !test ((locks true).replace "1n" "1")
#guard !test ((locks true).replace "0n" "0")
#guard !test ((locks true).replace "BigInt(NUMAGENT)" "NUMAGENT")
#guard !test ((locks false).replace "agentNum=i" "agentNum=1")
#guard !test ((locks false).replace "LOCK_INDEX=2" "LOCK_INDEX=0")
#guard !test ((locks false).replace "!==" "===")
#guard !test ((locks false).replace "started[i]" "started[0]")
#guard !test ((locks false).replace "woken,1" "woken,0")
#guard !test ((locks false).replace "'ok'" "'not-equal'")
#guard !test ((locks false).replace "$262.agent.report(status);" "")
#guard !test ((locks false).replace "$262.agent.leaving();" "return;")
#guard !test ((locks false) ++ "f();")

example : drive [.signal,.register 1,.register 0,.signal,.register 2,.signal] [] =
    ([none,some 1,some 0],[2]) := by kernel_rfl
example : evaluate .spin agents [some 0,none] = some (.wrongCount 1) := by kernel_rfl
example : evaluate .spin agents [some 0,none,some 1] = none := by kernel_rfl
example : evaluate .spin agents [some 2,some 0,some 1] =
    some (.wrongJoin (GeneratorMeta.ascii "201") (GeneratorMeta.ascii "012")) := by kernel_rfl
example : evaluate (.lock true) [1,0,2] [none,some 1,none,none,some 0,some 2] =
    some .success := by kernel_rfl
example : evaluate (.lock false) [2,0,1] [none,some 2,some 1] =
    some (.wrongNumber 1 [49] [48]) := by kernel_rfl
example : evaluate (.lock false) [2,0,1] [none,some 2,some 1,some 0] = none := by kernel_rfl
example : evaluate (.lock false) [2,0,1] [none,none] = none := by kernel_rfl
example : reports (.lock true) [2,0,1] [none,some 2,some 1] =
    ["2","0","1","ok","2","ok","1"].map GeneratorMeta.ascii := by kernel_rfl
example : reports .spin [0,1,2] [some 0,none] = [[48],[49],[50],[48]] := by kernel_rfl


end JsProof.Test262.AtomicFifo.Tests

#print axioms JsProof.Test262.AtomicFifo.Input
#print axioms JsProof.Test262.AtomicFifo.Attempt
#print axioms JsProof.Test262.AtomicFifo.Attempts
#print axioms JsProof.Test262.AtomicFifo.arrivals
#print axioms JsProof.Test262.AtomicFifo.woke
#print axioms JsProof.Test262.AtomicFifo.drive
#print axioms JsProof.Test262.AtomicFifo.Moves
#print axioms JsProof.Test262.AtomicFifo.Moves.driven
#print axioms JsProof.Test262.AtomicFifo.drives
#print axioms JsProof.Test262.AtomicFifo.moves_iff
#print axioms JsProof.Test262.AtomicFifo.Moves.fifo
#print axioms JsProof.Test262.AtomicFifo.Moves.empty
#print axioms JsProof.Test262.AtomicFifo.Moves.deterministic
#print axioms JsProof.Test262.AtomicFifo.pulse
#print axioms JsProof.Test262.AtomicFifo.first
#print axioms JsProof.Test262.AtomicFifo.Executes
#print axioms JsProof.Test262.AtomicFifo.Linked
#print axioms JsProof.Test262.AtomicFifo.Moves.linked
#print axioms JsProof.Test262.AtomicFifo.Executes.deterministic
#print axioms JsProof.Test262.AtomicFifo.Executes.fifo
#print axioms JsProof.Test262.AtomicFifo.executes_iff
#print axioms JsProof.Test262.AtomicFifo.Kind
#print axioms JsProof.Test262.AtomicFifo.agents
#print axioms JsProof.Test262.AtomicFifo.Kind.view
#print axioms JsProof.Test262.AtomicFifo.Kind.layout
#print axioms JsProof.Test262.AtomicFifo.Kind.counter
#print axioms JsProof.Test262.AtomicFifo.Kind.gate
#print axioms JsProof.Test262.AtomicFifo.Kind.span
#print axioms JsProof.Test262.AtomicFifo.Kind.cells
#print axioms JsProof.Test262.AtomicFifo.ValidOrder
#print axioms JsProof.Test262.AtomicFifo.direct
#print axioms JsProof.Test262.AtomicFifo.addresses
#print axioms JsProof.Test262.AtomicFifo.single
#print axioms JsProof.Test262.AtomicFifo.returns
#print axioms JsProof.Test262.AtomicFifo.readiness
#print axioms JsProof.Test262.AtomicFifo.Device
#print axioms JsProof.Test262.AtomicFifo.Device.physical
#print axioms JsProof.Test262.AtomicFifo.Device.append
#print axioms JsProof.Test262.AtomicFifo.Device.ordered
#print axioms JsProof.Test262.AtomicFifo.readBit
#print axioms JsProof.Test262.AtomicFifo.writeBit
#print axioms JsProof.Test262.AtomicFifo.claimLock
#print axioms JsProof.Test262.AtomicFifo.bitChecks
#print axioms JsProof.Test262.AtomicFifo.polling
#print axioms JsProof.Test262.AtomicFifo.Kind.turn
#print axioms JsProof.Test262.AtomicFifo.Kind.ending
#print axioms JsProof.Test262.AtomicFifo.turn
#print axioms JsProof.Test262.AtomicFifo.turn_commit
#print axioms JsProof.Test262.AtomicFifo.Available
#print axioms JsProof.Test262.AtomicFifo.Admission
#print axioms JsProof.Test262.AtomicFifo.admit
#print axioms JsProof.Test262.AtomicFifo.Physical
#print axioms JsProof.Test262.AtomicFifo.readAll
#print axioms JsProof.Test262.AtomicFifo.physical
#print axioms JsProof.Test262.AtomicFifo.digit
#print axioms JsProof.Test262.AtomicFifo.digit_input
#print axioms JsProof.Test262.AtomicFifo.join
#print axioms JsProof.Test262.AtomicFifo.dense
#print axioms JsProof.Test262.AtomicFifo.render_digits
#print axioms JsProof.Test262.AtomicFifo.chars
#print axioms JsProof.Test262.AtomicFifo.digit_inj
#print axioms JsProof.Test262.AtomicFifo.join_inj
#print axioms JsProof.Test262.AtomicFifo.Verdict
#print axioms JsProof.Test262.AtomicFifo.gate
#print axioms JsProof.Test262.AtomicFifo.gate_completed
#print axioms JsProof.Test262.AtomicFifo.locking
#print axioms JsProof.Test262.AtomicFifo.lock_completed
#print axioms JsProof.Test262.AtomicFifo.evaluate
#print axioms JsProof.Test262.AtomicFifo.completed
#print axioms JsProof.Test262.AtomicFifo.Kind.probes
#print axioms JsProof.Test262.AtomicFifo.Verdict.comparisons
#print axioms JsProof.Test262.AtomicFifo.wire
#print axioms JsProof.Test262.AtomicFifo.reports
#print axioms JsProof.Test262.AtomicFifo.Transcript
#print axioms JsProof.Test262.AtomicFifo.Realized
#print axioms JsProof.Test262.AtomicFifo.Transcript.size
#print axioms JsProof.Test262.AtomicFifo.Transcript.success
#print axioms JsProof.Test262.AtomicFifo.Transcript.realized
#print axioms JsProof.Test262.AtomicFifo.Transcript.concrete
#print axioms JsProof.Test262.AtomicFifo.Transcript.unique
#print axioms JsProof.Test262.AtomicFifo.paired
#print axioms JsProof.Test262.AtomicFifo.paired_calls
#print axioms JsProof.Test262.AtomicFifo.allHit
#print axioms JsProof.Test262.AtomicFifo.lock_hit
#print axioms JsProof.Test262.AtomicFifo.passing
#print axioms JsProof.Test262.AtomicFifo.missed
#print axioms JsProof.Test262.AtomicFifo.reordered
#print axioms JsProof.Test262.AtomicFifo.mismatch
#print axioms JsProof.Test262.AtomicFifo.retry
#print axioms JsProof.Test262.AtomicFifo.no_terminal
#print axioms JsProof.Test262.AtomicFifo.field
#print axioms JsProof.Test262.AtomicFifo.report
#print axioms JsProof.Test262.AtomicFifo.acquire
#print axioms JsProof.Test262.AtomicFifo.worker
#print axioms JsProof.Test262.AtomicFifo.accepted
#print axioms JsProof.Test262.AtomicFifo.Generated
#print axioms JsProof.Test262.AtomicFifo.generated
#print axioms JsProof.Test262.AtomicFifo.start
#print axioms JsProof.Test262.AtomicFifo.Started
#print axioms JsProof.Test262.AtomicFifo.started
#print axioms JsProof.Test262.AtomicFifo.lex
#print axioms JsProof.Test262.AtomicFifo.Program
#print axioms JsProof.Test262.AtomicFifo.identify
#print axioms JsProof.Test262.AtomicFifo.countTag
#print axioms JsProof.Test262.AtomicFifo.setup
#print axioms JsProof.Test262.AtomicFifo.allocate
#print axioms JsProof.Test262.AtomicFifo.broadcast
#print axioms JsProof.Test262.AtomicFifo.push
#print axioms JsProof.Test262.AtomicFifo.array
#print axioms JsProof.Test262.AtomicFifo.yieldAfter
#print axioms JsProof.Test262.AtomicFifo.signal
#print axioms JsProof.Test262.AtomicFifo.claim
#print axioms JsProof.Test262.AtomicFifo.label
#print axioms JsProof.Test262.AtomicFifo.spin
#print axioms JsProof.Test262.AtomicFifo.message
#print axioms JsProof.Test262.AtomicFifo.locks
#print axioms JsProof.Test262.AtomicFifo.body
#print axioms JsProof.Test262.AtomicFifo.linked
#print axioms JsProof.Test262.AtomicFifo.parse
#print axioms JsProof.Test262.AtomicFifo.Spawned
#print axioms JsProof.Test262.AtomicFifo.consumed
#print axioms JsProof.Test262.AtomicFifo.canonical
#print axioms JsProof.Test262.AtomicFifo.run
#print axioms JsProof.Test262.AtomicFifo.DifferentResult
#print axioms JsProof.Test262.AtomicFifo.possible_failure
#print axioms JsProof.Test262.AtomicFifo.WakeContract
#print axioms JsProof.Test262.AtomicFifo.Classified
#print axioms JsProof.Test262.AtomicFifo.Runs
#print axioms JsProof.Test262.AtomicFifo.run_iff
#print axioms JsProof.Test262.AtomicFifo.Runs.alternative
#print axioms JsProof.Test262.AtomicFifo.succeeds
#print axioms JsProof.Test262.AtomicFifo.check
#print axioms JsProof.Test262.AtomicFifo.Effects
#print axioms JsProof.Test262.AtomicFifo.succeeds_iff
#print axioms JsProof.Test262.AtomicFifo.check_iff
#print axioms JsProof.Test262.AtomicFifo.Pass
#print axioms JsProof.Test262.AtomicFifo.pass_both
#print axioms JsProof.Test262.AtomicFifo.pass_sloppy
#print axioms JsProof.Test262.AtomicFifo.pass_strict
#print axioms JsProof.Test262.AtomicFifo.replay
#print axioms JsProof.Test262.AtomicFifo.Pass.classifies
