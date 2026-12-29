import Test262AsyncAtomicAgent
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncAtomicAgent.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p

def lead :=
  "assert.sameValue(typeof Atomics.waitAsync, 'function', 'The value of `typeof Atomics.waitAsync` is \"function\"');"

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


def report (x : String) := "$262.agent.report(" ++ x ++ ");"
def claim (x : String) := "assert.sameValue(await $262.agent.getReportAsync()," ++ x ++ ",'report');"
def last := "}).then($DONE,$DONE);"

def observer (v x y : String) (param := " agentCount") (a := "=>")
    (tail := last) (want := "0") (count := "") :=
  let one := if v = "i64a" then "1n" else "1"
  let amount := if count.isEmpty then one else count
  "$262.agent.safeBroadcastAsync(" ++ v ++ ",RUNNING," ++ one ++ ").then(async" ++ param ++ a ++
  "{assert.sameValue(agentCount," ++ amount ++ ",'count');" ++ claim x ++ claim y ++
  "assert.sameValue(Atomics.notify(" ++ v ++ ",0,1)," ++ want ++ ",'empty');" ++ tail

def saved (v : String) (x := "value.toString()") (y := "'not-equal'") (field := ".value")
    (param := " agentCount") (a := "=>") (tail := last) (want := "0") (count := "") :=
  let suffix := if v = "i64a" then "n" else ""
  lead ++ start v ("const value=42" ++ suffix ++ ";") ++
    report ("Atomics.store(" ++ v ++ ",0,42" ++ suffix ++ ")") ++
    report ("Atomics.waitAsync(" ++ v ++ ",0,0" ++ suffix ++ ")" ++ field) ++
    leave ++ allocation v ++ observer v x y param a tail want count

def caught (id : String) (arg := "Symbol('test')") (result := "'x '+error.name") :=
  "try{Atomics.waitAsync(i32a,0,0," ++ arg ++ ");}catch(error){status" ++ id ++ "=" ++ result ++ ";}"

def exercise (arg := "Symbol()") (which := "status2") (status := "'x '+error.name")
    (value := "'x TypeError'") :=
  lead ++ start "i32a" ++ "let status1='';let status2='';" ++ caught "1" ++ caught "2" arg status ++
    report "status1" ++ report which ++ leave ++ allocation "i32a" ++
    observer "i32a" "'x TypeError'" value " (agentCount)"

example : test (saved "i32a") = true := by kernel_rfl
example : test (saved "i64a" (param := "(agentCount)")) true = true := by kernel_rfl
example : test exercise = true := by kernel_rfl
example : test (saved "i64a" (field := ".async")) = false := by kernel_rfl
example : test (saved "i32a" (field := "")) = false := by kernel_rfl
example : test (saved "i64a" (x := "'not-equal'") (y := "'42'")) = false := by kernel_rfl
example : test (saved "i64a" (x := "'42n'")) = false := by kernel_rfl
example : test (saved "i64a" (count := "1")) = false := by kernel_rfl
example : test (saved "i64a" (want := "1")) = false := by kernel_rfl
example : test (saved "i32a" (param := "\n(agentCount)")) = false := by kernel_rfl
example : test (saved "i32a" (a := "\n=>")) = false := by kernel_rfl
example : test (saved "i64a" (tail := "}).then($DONE);")) = false := by kernel_rfl
example : test (saved "i32a" ++ "$DONE();") = false := by kernel_rfl
example : test (exercise (status := "''") (value := "''")) = false := by kernel_rfl
example : test (exercise "0") = false := by kernel_rfl
example : test (exercise "Symbol()" "status1") = false := by kernel_rfl

example : availability true [.poll,.read [97],.read [98]] = [false,true] := by rfl
example : availability true [.read [97],.poll,.read [98]] = [true,false] := by rfl
example : postcheck 1 0 = .rejected (.testError 0) := by rfl


end JsProof.Test262.AsyncAtomicAgent.Tests

#print axioms JsProof.Test262.AsyncAtomicAgent.Work
#print axioms JsProof.Test262.AsyncAtomicAgent.Ledger
#print axioms JsProof.Test262.AsyncAtomicAgent.Job
#print axioms JsProof.Test262.AsyncAtomicAgent.value
#print axioms JsProof.Test262.AsyncAtomicAgent.unit
#print axioms JsProof.Test262.AsyncAtomicAgent.message
#print axioms JsProof.Test262.AsyncAtomicAgent.append
#print axioms JsProof.Test262.AsyncAtomicAgent.queue
#print axioms JsProof.Test262.AsyncAtomicAgent.suspend
#print axioms JsProof.Test262.AsyncAtomicAgent.offered
#print axioms JsProof.Test262.AsyncAtomicAgent.order
#print axioms JsProof.Test262.AsyncAtomicAgent.Frame
#print axioms JsProof.Test262.AsyncAtomicAgent.suspend_total
#print axioms JsProof.Test262.AsyncAtomicAgent.pop
#print axioms JsProof.Test262.AsyncAtomicAgent.popped
#print axioms JsProof.Test262.AsyncAtomicAgent.blank
#print axioms JsProof.Test262.AsyncAtomicAgent.amount
#print axioms JsProof.Test262.AsyncAtomicAgent.count_value
#print axioms JsProof.Test262.AsyncAtomicAgent.watched
#print axioms JsProof.Test262.AsyncAtomicAgent.Base
#print axioms JsProof.Test262.AsyncAtomicAgent.Base.shifted
#print axioms JsProof.Test262.AsyncAtomicAgent.Base.next
#print axioms JsProof.Test262.AsyncAtomicAgent.scriptStart
#print axioms JsProof.Test262.AsyncAtomicAgent.Launch
#print axioms JsProof.Test262.AsyncAtomicAgent.Reading
#print axioms JsProof.Test262.AsyncAtomicAgent.launched
#print axioms JsProof.Test262.AsyncAtomicAgent.relay
#print axioms JsProof.Test262.AsyncAtomicAgent.relayed
#print axioms JsProof.Test262.AsyncAtomicAgent.enter
#print axioms JsProof.Test262.AsyncAtomicAgent.entered
#print axioms JsProof.Test262.AsyncAtomicAgent.Started
#print axioms JsProof.Test262.AsyncAtomicAgent.started
#print axioms JsProof.Test262.AsyncAtomicAgent.adoption
#print axioms JsProof.Test262.AsyncAtomicAgent.adopt
#print axioms JsProof.Test262.AsyncAtomicAgent.adopted
#print axioms JsProof.Test262.AsyncAtomicAgent.read
#print axioms JsProof.Test262.AsyncAtomicAgent.resuming
#print axioms JsProof.Test262.AsyncAtomicAgent.present
#print axioms JsProof.Test262.AsyncAtomicAgent.read_total
#print axioms JsProof.Test262.AsyncAtomicAgent.read_next
#print axioms JsProof.Test262.AsyncAtomicAgent.resumed
#print axioms JsProof.Test262.AsyncAtomicAgent.Pair
#print axioms JsProof.Test262.AsyncAtomicAgent.paired
#print axioms JsProof.Test262.AsyncAtomicAgent.Pair.unique
#print axioms JsProof.Test262.AsyncAtomicAgent.forward
#print axioms JsProof.Test262.AsyncAtomicAgent.Result
#print axioms JsProof.Test262.AsyncAtomicAgent.report
#print axioms JsProof.Test262.AsyncAtomicAgent.FinishedJobs
#print axioms JsProof.Test262.AsyncAtomicAgent.forwarded
#print axioms JsProof.Test262.AsyncAtomicAgent.FinishedJobs.unique
#print axioms JsProof.Test262.AsyncAtomicAgent.extra
#print axioms JsProof.Test262.AsyncAtomicAgent.extra_reports
#print axioms JsProof.Test262.AsyncAtomicAgent.stable
#print axioms JsProof.Test262.AsyncAtomicAgent.extra_read
#print axioms JsProof.Test262.AsyncAtomicAgent.extended
#print axioms JsProof.Test262.AsyncAtomicAgent.ordered
#print axioms JsProof.Test262.AsyncAtomicAgent.shared
#print axioms JsProof.Test262.AsyncAtomicAgent.representative
#print axioms JsProof.Test262.AsyncAtomicAgent.Program
#print axioms JsProof.Test262.AsyncAtomicAgent.Program.checks
#print axioms JsProof.Test262.AsyncAtomicAgent.run
#print axioms JsProof.Test262.AsyncAtomicAgent.Runs
#print axioms JsProof.Test262.AsyncAtomicAgent.run_iff
#print axioms JsProof.Test262.AsyncAtomicAgent.Runs.immediate
#print axioms JsProof.Test262.AsyncAtomicAgent.Runs.truthy
#print axioms JsProof.Test262.AsyncAtomicAgent.availability
#print axioms JsProof.Test262.AsyncAtomicAgent.arrival_length
#print axioms JsProof.Test262.AsyncAtomicAgent.Runs.delivery
#print axioms JsProof.Test262.AsyncAtomicAgent.Completed
#print axioms JsProof.Test262.AsyncAtomicAgent.completed
#print axioms JsProof.Test262.AsyncAtomicAgent.Completed.once
#print axioms JsProof.Test262.AsyncAtomicAgent.lex
#print axioms JsProof.Test262.AsyncAtomicAgent.parent
#print axioms JsProof.Test262.AsyncAtomicAgent.assertion
#print axioms JsProof.Test262.AsyncAtomicAgent.continuation
#print axioms JsProof.Test262.AsyncAtomicAgent.linked
#print axioms JsProof.Test262.AsyncAtomicAgent.header
#print axioms JsProof.Test262.AsyncAtomicAgent.readProgram
#print axioms JsProof.Test262.AsyncAtomicAgent.parse
#print axioms JsProof.Test262.AsyncAtomicAgent.consumed
#print axioms JsProof.Test262.AsyncAtomicAgent.Spawned
#print axioms JsProof.Test262.AsyncAtomicAgent.generated
#print axioms JsProof.Test262.AsyncAtomicAgent.postcheck
#print axioms JsProof.Test262.AsyncAtomicAgent.last_error
#print axioms JsProof.Test262.AsyncAtomicAgent.Observed
#print axioms JsProof.Test262.AsyncAtomicAgent.Runs.observed
#print axioms JsProof.Test262.AsyncAtomicAgent.succeeds
#print axioms JsProof.Test262.AsyncAtomicAgent.check
#print axioms JsProof.Test262.AsyncAtomicAgent.Effects
#print axioms JsProof.Test262.AsyncAtomicAgent.succeeds_iff
#print axioms JsProof.Test262.AsyncAtomicAgent.check_iff
#print axioms JsProof.Test262.AsyncAtomicAgent.Pass
#print axioms JsProof.Test262.AsyncAtomicAgent.pass_both
#print axioms JsProof.Test262.AsyncAtomicAgent.pass_sloppy
#print axioms JsProof.Test262.AsyncAtomicAgent.pass_strict
#print axioms JsProof.Test262.AsyncAtomicAgent.replay
#print axioms JsProof.Test262.AsyncAtomicAgent.Pass.observes
#print axioms JsProof.Test262.AsyncAtomicAgent.Pass.extension
#print axioms JsProof.Test262.AsyncAtomicAgent.Pass.witness
