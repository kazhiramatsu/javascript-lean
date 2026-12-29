import Test262AtomicAgentMoments
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicAgent.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p


def start (view := "i32a") (decl := "") (index := "${RUNNING}") :=
  "const RUNNING=1;" ++ decl ++ "$262.agent.start(`" ++
  "$262.agent.receiveBroadcast(function(sab){const " ++ view ++ "=new " ++
  (if view = "i64a" then "BigInt64Array" else "Int32Array") ++ "(sab);" ++
  "Atomics.add(" ++ view ++ "," ++ index ++ "," ++ (if view = "i64a" then "1n" else "1") ++ ");"

def leave := "$262.agent.leaving();});`);"

def allocation (v : String) (n := "4") :=
  let ctor := if v = "i64a" then "BigInt64Array" else "Int32Array"
  "const " ++ v ++ "=new " ++ ctor ++ "(new SharedArrayBuffer(" ++ ctor ++
    ".BYTES_PER_ELEMENT*" ++ n ++ "));"

def observe (v : String) :=
  "$262.agent.safeBroadcast(" ++ v ++ ");$262.agent.waitUntil(" ++ v ++ ",RUNNING," ++
    (if v = "i64a" then "1n" else "1") ++ ");"

def post (n := "0") := "assert.sameValue(Atomics.notify(i32a,0,1)," ++ n ++ ",'empty');"

def ready (idx := "${RUNNING}") (stop := leave) :=
  start "i32a" "" idx ++ stop ++ allocation "i32a" "2" ++ observe "i32a"

def checkOne (x : String) := "assert.sameValue($262.agent.getReport()," ++ x ++ ",'test');"
def report (x : String) := "$262.agent.report(" ++ x ++ ");"

def saved (v : String) (expr := "${value}") (expect := "'42'") :=
  let big := v = "i64a"
  let init := allocation v
  let bind := if big then "const value='42n';" ++ init else "var value=42;"
  start v bind ++ report ("Atomics.store(" ++ v ++ ",0," ++ expr ++ ")") ++
    report ("Atomics.wait(" ++ v ++ ",0," ++ (if big then "0n" else "0") ++ ")") ++
    leave ++ (if big then "" else init) ++ observe v ++ "$262.agent.tryYield();" ++
    checkOne expect ++ checkOne "'not-equal'"

def caught (i : String) (argument := "Symbol()") :=
  "try{Atomics.wait(i32a,0,0," ++ argument ++ ");}catch(error){status" ++ i ++ "='hit';}"

def exercise (arg := "Symbol()") :=
  start "i32a" ++ "let status1='';let status2='';" ++ caught "1" ++ caught "2" arg ++
  report "status1" ++ report "status2" ++ leave ++ allocation "i32a" ++ observe "i32a" ++
  checkOne "'hit'" ++ checkOne "'hit'"

def deadline :=
  start "i32a" "const TIMEOUT=$262.agent.timeouts.small;" ++
    report "Atomics.wait(i32a,0,44,${TIMEOUT})" ++
    report "Atomics.wait(i32a,0,251.4,${TIMEOUT})" ++
    leave ++ allocation "i32a" ++ observe "i32a" ++
    checkOne "'not-equal'" ++ checkOne "'not-equal'"

example : test (ready ++ post) = true := by kernel_rfl
example : test (saved "i32a" "${value}" "value.toString()") true = true := by kernel_rfl
example : test (saved "i64a") = true := by kernel_rfl
example : test exercise = true := by kernel_rfl
example : test deadline = true := by kernel_rfl
example : test (exercise "0") = false := by kernel_rfl
example : test (exercise "poisonedValueOf") = false := by kernel_rfl
example : test (ready "0" ++ post) = false := by kernel_rfl
example : test (ready "${value}" ++ post) = false := by kernel_rfl
example : test (ready "${RUNNING++}" ++ post) = false := by kernel_rfl
example : test (ready "${RUNNING}" "$262.agent.leaving();});f();`);" ++ post) = false := by kernel_rfl
example : test (ready "${RUNNING}" "});`);" ++ post) = false := by kernel_rfl
example : test (ready ++ post "1") = false := by kernel_rfl
example : test (ready ++ post ++ "foo();") = false := by kernel_rfl
example : test (saved "i64a" "42") = false := by kernel_rfl
example : test (saved "i32a" "42n") = false := by kernel_rfl
example : test (saved "i32a" "42" "'not-equal'") = false := by kernel_rfl
example : test (saved "i32a" ++ checkOne "'extra'") = false := by kernel_rfl
example : test (start "i32a" ++ leave ++ allocation "i64a" ++ observe "i64a" ++ post)
    = false := by kernel_rfl
example : test (ready ++ checkOne "'unexpected'") = false := by kernel_rfl
example : test ready = false := by kernel_rfl
example : test (ready "${TIMEOUT}" ++ post) = false := by kernel_rfl

def pairs :=
  "const poisonedValueOf={valueOf:function(){throw new Test262Error('should not evaluate this code');}};" ++
  "const poisonedToPrimitive={[Symbol.toPrimitive]:function(){" ++
    "throw new Test262Error('passing a poisoned object using @@ToPrimitive');}};"

def guardIndex (n obj : String) :=
  "try{Atomics.wait(i32a,Symbol('not-a-number')," ++ obj ++ "," ++ obj ++ ");}" ++
  "catch(error){status" ++ n ++ "='error-before-coercion';}"

def stress :=
  "const RUNNING=1;$262.agent.start(`" ++ pairs ++
  "$262.agent.receiveBroadcast(function(sab){const i32a=new Int32Array(sab);" ++
  "Atomics.add(i32a,${RUNNING},1);let status1='';let status2='';" ++
  guardIndex "1" "poisonedValueOf" ++ guardIndex "2" "poisonedToPrimitive" ++
  report "status1" ++ report "status2" ++ leave ++ allocation "i32a" ++ observe "i32a" ++
  checkOne "'error-before-coercion'" ++ checkOne "'error-before-coercion'" ++ post

example : test stress true = true := by kernel_rfl


end JsProof.Test262.AtomicAgent.Tests

#print axioms JsProof.Test262.AtomicAgent.Mail
#print axioms JsProof.Test262.AtomicAgent.Event
#print axioms JsProof.Test262.AtomicAgent.Step
#print axioms JsProof.Test262.AtomicAgent.Steps
#print axioms JsProof.Test262.AtomicAgent.initial
#print axioms JsProof.Test262.AtomicAgent.Accounted
#print axioms JsProof.Test262.AtomicAgent.initial_ok
#print axioms JsProof.Test262.AtomicAgent.Step.preserves
#print axioms JsProof.Test262.AtomicAgent.Steps.preserves
#print axioms JsProof.Test262.AtomicAgent.Finished
#print axioms JsProof.Test262.AtomicAgent.received_all
#print axioms JsProof.Test262.AtomicAgent.Steps.append
#print axioms JsProof.Test262.AtomicAgent.drain
#print axioms JsProof.Test262.AtomicAgent.remaining
#print axioms JsProof.Test262.AtomicAgent.started
#print axioms JsProof.Test262.AtomicAgent.progress
#print axioms JsProof.Test262.AtomicAgent.View
#print axioms JsProof.Test262.AtomicAgent.View.layout
#print axioms JsProof.Test262.AtomicAgent.View.format
#print axioms JsProof.Test262.AtomicAgent.View.word
#print axioms JsProof.Test262.AtomicAgent.View.data
#print axioms JsProof.Test262.AtomicAgent.View.counter
#print axioms JsProof.Test262.AtomicAgent.separate
#print axioms JsProof.Test262.AtomicAgent.indexOne
#print axioms JsProof.Test262.AtomicAgent.access
#print axioms JsProof.Test262.AtomicAgent.mark
#print axioms JsProof.Test262.AtomicAgent.marked
#print axioms JsProof.Test262.AtomicAgent.bit
#print axioms JsProof.Test262.AtomicAgent.compared
#print axioms JsProof.Test262.AtomicAgent.counterOp
#print axioms JsProof.Test262.AtomicAgent.counterLog
#print axioms JsProof.Test262.AtomicAgent.step_memory
#print axioms JsProof.Test262.AtomicAgent.counter_memory
#print axioms JsProof.Test262.AtomicAgent.finished_counter
#print axioms JsProof.Test262.AtomicAgent.Merge
#print axioms JsProof.Test262.AtomicAgent.merge_exists
#print axioms JsProof.Test262.AtomicAgent.Together
#print axioms JsProof.Test262.AtomicAgent.Together.unique
#print axioms JsProof.Test262.AtomicAgent.Together.frame
#print axioms JsProof.Test262.AtomicAgent.Ordered
#print axioms JsProof.Test262.AtomicAgent.Ordered.tail
#print axioms JsProof.Test262.AtomicAgent.Merge.interleave
#print axioms JsProof.Test262.AtomicAgent.counter_sc
#print axioms JsProof.Test262.AtomicAgent.interleaved
#print axioms JsProof.Test262.AtomicAgent.Bindings
#print axioms JsProof.Test262.AtomicAgent.Status
#print axioms JsProof.Test262.AtomicAgent.Status.render
#print axioms JsProof.Test262.AtomicAgent.Trial
#print axioms JsProof.Test262.AtomicAgent.Trial.call
#print axioms JsProof.Test262.AtomicAgent.Failure
#print axioms JsProof.Test262.AtomicAgent.attempt
#print axioms JsProof.Test262.AtomicAgent.Caught
#print axioms JsProof.Test262.AtomicAgent.caught_iff
#print axioms JsProof.Test262.AtomicAgent.Caught.committed
#print axioms JsProof.Test262.AtomicAgent.symbol_index
#print axioms JsProof.Test262.AtomicAgent.symbol_value
#print axioms JsProof.Test262.AtomicAgent.View.zero
#print axioms JsProof.Test262.AtomicAgent.symbol_time
#print axioms JsProof.Test262.AtomicAgent.timeout_throw
#print axioms JsProof.Test262.AtomicAgent.fraction
#print axioms JsProof.Test262.AtomicAgent.converted
#print axioms JsProof.Test262.AtomicAgent.render_number
#print axioms JsProof.Test262.AtomicAgent.render_integer
#print axioms JsProof.Test262.AtomicAgent.spelling
#print axioms JsProof.Test262.AtomicAgent.spelled
#print axioms JsProof.Test262.AtomicAgent.written
#print axioms JsProof.Test262.AtomicAgent.fill
#print axioms JsProof.Test262.AtomicAgent.stored
#print axioms JsProof.Test262.AtomicAgent.changed
#print axioms JsProof.Test262.AtomicAgent.mismatch
#print axioms JsProof.Test262.AtomicAgent.reads
#print axioms JsProof.Test262.AtomicAgent.untouched
#print axioms JsProof.Test262.AtomicAgent.mismatches
#print axioms JsProof.Test262.AtomicAgent.capability
#print axioms JsProof.Test262.AtomicAgent.Body
#print axioms JsProof.Test262.AtomicAgent.Summary
#print axioms JsProof.Test262.AtomicAgent.writeReport
#print axioms JsProof.Test262.AtomicAgent.twoMismatches
#print axioms JsProof.Test262.AtomicAgent.caughtReports
#print axioms JsProof.Test262.AtomicAgent.worker
#print axioms JsProof.Test262.AtomicAgent.Executed
#print axioms JsProof.Test262.AtomicAgent.worker_iff
#print axioms JsProof.Test262.AtomicAgent.Executed.memory
#print axioms JsProof.Test262.AtomicAgent.Executed.unique
#print axioms JsProof.Test262.AtomicAgent.Executed.shared
#print axioms JsProof.Test262.AtomicAgent.sent
#print axioms JsProof.Test262.AtomicAgent.Steps.produced
#print axioms JsProof.Test262.AtomicAgent.published
#print axioms JsProof.Test262.AtomicAgent.timeline
#print axioms JsProof.Test262.AtomicAgent.timeline_merged
#print axioms JsProof.Test262.AtomicAgent.Executed.timeline
#print axioms JsProof.Test262.AtomicAgent.Executed.finishes
#print axioms JsProof.Test262.AtomicAgent.part
#print axioms JsProof.Test262.AtomicAgent.Scanner.ordinary
#print axioms JsProof.Test262.AtomicAgent.Scanner.scan
#print axioms JsProof.Test262.AtomicAgent.Scanner.Scanned
#print axioms JsProof.Test262.AtomicAgent.Scanner.scan_sound
#print axioms JsProof.Test262.AtomicAgent.lex
#print axioms JsProof.Test262.AtomicAgent.scanned
#print axioms JsProof.Test262.AtomicAgent.scanWorker
#print axioms JsProof.Test262.AtomicAgent.worker_scanned
#print axioms JsProof.Test262.AtomicAgent.Context
#print axioms JsProof.Test262.AtomicAgent.Context.bind
#print axioms JsProof.Test262.AtomicAgent.substitutions
#print axioms JsProof.Test262.AtomicAgent.host
#print axioms JsProof.Test262.AtomicAgent.header
#print axioms JsProof.Test262.AtomicAgent.expand
#print axioms JsProof.Test262.AtomicAgent.Expanded
#print axioms JsProof.Test262.AtomicAgent.expanded
#print axioms JsProof.Test262.AtomicAgent.View.name
#print axioms JsProof.Test262.AtomicAgent.View.ctor
#print axioms JsProof.Test262.AtomicAgent.View.literal
#print axioms JsProof.Test262.AtomicAgent.thrower
#print axioms JsProof.Test262.AtomicAgent.paired
#print axioms JsProof.Test262.AtomicAgent.bindings
#print axioms JsProof.Test262.AtomicAgent.trial
#print axioms JsProof.Test262.AtomicAgent.raising
#print axioms JsProof.Test262.AtomicAgent.workerCall
#print axioms JsProof.Test262.AtomicAgent.storing
#print axioms JsProof.Test262.AtomicAgent.fractional
#print axioms JsProof.Test262.AtomicAgent.receive
#print axioms JsProof.Test262.AtomicAgent.child
#print axioms JsProof.Test262.AtomicAgent.child_read
#print axioms JsProof.Test262.AtomicAgent.Limit
#print axioms JsProof.Test262.AtomicAgent.Limit.count
#print axioms JsProof.Test262.AtomicAgent.one
#print axioms JsProof.Test262.AtomicAgent.Notice
#print axioms JsProof.Test262.AtomicAgent.validNotice
#print axioms JsProof.Test262.AtomicAgent.CorrectNotice
#print axioms JsProof.Test262.AtomicAgent.notice_iff
#print axioms JsProof.Test262.AtomicAgent.CorrectNotice.unchanged
#print axioms JsProof.Test262.AtomicAgent.Program
#print axioms JsProof.Test262.AtomicAgent.run
#print axioms JsProof.Test262.AtomicAgent.Runs
#print axioms JsProof.Test262.AtomicAgent.run_iff
#print axioms JsProof.Test262.AtomicAgent.Runs.observed
#print axioms JsProof.Test262.AtomicAgent.makeView
#print axioms JsProof.Test262.AtomicAgent.setup
#print axioms JsProof.Test262.AtomicAgent.afterStart
#print axioms JsProof.Test262.AtomicAgent.broadcast
#print axioms JsProof.Test262.AtomicAgent.reportValue
#print axioms JsProof.Test262.AtomicAgent.readChecks
#print axioms JsProof.Test262.AtomicAgent.notice
#print axioms JsProof.Test262.AtomicAgent.continuation
#print axioms JsProof.Test262.AtomicAgent.linked
#print axioms JsProof.Test262.AtomicAgent.readProgram
#print axioms JsProof.Test262.AtomicAgent.parse
#print axioms JsProof.Test262.AtomicAgent.consumed
#print axioms JsProof.Test262.AtomicAgent.Spawned
#print axioms JsProof.Test262.AtomicAgent.generated
#print axioms JsProof.Test262.AtomicAgent.succeeds
#print axioms JsProof.Test262.AtomicAgent.check
#print axioms JsProof.Test262.AtomicAgent.Effects
#print axioms JsProof.Test262.AtomicAgent.succeeds_iff
#print axioms JsProof.Test262.AtomicAgent.check_iff
#print axioms JsProof.Test262.AtomicAgent.Pass
#print axioms JsProof.Test262.AtomicAgent.pass_both
#print axioms JsProof.Test262.AtomicAgent.pass_sloppy
#print axioms JsProof.Test262.AtomicAgent.pass_strict
#print axioms JsProof.Test262.AtomicAgent.replay
#print axioms JsProof.Test262.AtomicAgent.Pass.worker
#print axioms JsProof.Test262.AtomicAgent.Pass.witness
#print axioms JsProof.Test262.AtomicAgent.precise
#print axioms JsProof.Test262.AtomicAgent.worker_order
#print axioms JsProof.Test262.AtomicAgent.fractional_order
#print axioms JsProof.Test262.AtomicAgent.stored_order
