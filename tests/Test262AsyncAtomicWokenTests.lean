import Test262AsyncAtomicWoken
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncAtomicWoken.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p

def lead :=
  "assert.sameValue(typeof Atomics.waitAsync, 'function', 'The value of `typeof Atomics.waitAsync` is \"function\"');"





def program (big : Bool) (n := "1") (status := "ok") (repeatCheck := true)
    (testOp := "<") (mark := "${RUNNING}") (delay := "${TIMEOUT}") (limit := "huge")
    (bridge := " ") (msg := "duration") (clock := "monotonicNow") (expect := "TIMEOUT")
    (cap := "4") (finish := "$DONE") (pause := "await ") (release := "leaving")
    (arg := "0") (count := "0") (suffixStatus := "ok") :=
  let view := if big then "i64a" else "i32a"
  let ctor := if big then "BigInt64Array" else "Int32Array"
  let suf := if big then "n" else ""
  let checks := if big then
    "const result=await $262.agent.getReportAsync();assert.sameValue(result,'" ++ status ++
      "','first');" ++ (if repeatCheck then
        "assert.sameValue(result,'" ++ suffixStatus ++ "','second');" else "")
    else "assert.sameValue(await $262.agent.getReportAsync(),'" ++ status ++ "','single');"
  lead ++ "const RUNNING=1;const TIMEOUT=$262.agent.timeouts." ++ limit ++
    ";const " ++ view ++ "=new " ++ ctor ++ "(new SharedArrayBuffer(" ++ ctor ++
    ".BYTES_PER_ELEMENT*" ++ cap ++ "));$262.agent.start(`$262.agent.receiveBroadcast(async" ++
    bridge ++ "(sab)=>{const " ++ view ++ "=new " ++ ctor ++ "(sab); Atomics.add(" ++
    view ++ "," ++ mark ++ ",1" ++ suf ++ ");const before=$262.agent.monotonicNow();" ++
    "const unpark=" ++ pause ++ "Atomics.waitAsync(" ++ view ++ ",0," ++ arg ++ suf ++
    "," ++ delay ++ ").value;const duration=$262.agent." ++ clock ++ "()-before;" ++
    "$262.agent.report(" ++ msg ++ ");$262.agent.report(unpark);$262.agent." ++ release ++
    "();});`);$262.agent.safeBroadcastAsync(" ++ view ++ ",RUNNING,1" ++ suf ++
    ").then(async agentCount=>{assert.sameValue(agentCount,1" ++ suf ++ ",'count');" ++
    "assert.sameValue(Atomics.notify(" ++ view ++ ",0)," ++ n ++ ",'first count');" ++
    (if big then "const " else "let ") ++
    "lapse=await $262.agent.getReportAsync();assert(lapse" ++ testOp ++ expect ++
    ",'wait');" ++ checks ++ "assert.sameValue(Atomics.notify(" ++ view ++ ",0)," ++ count ++
    ",'count');}).then($DONE," ++ finish ++ ");"

open AsyncAtomicNotify (notifiedText)
open AsyncAtomicWake (Sample)
def p : Program := ⟨.cells,1,[notifiedText],0⟩
def q : Program := ⟨.words,1,[notifiedText,notifiedText],0⟩

example : check p = true := by kernel_rfl
example : check q = true := by kernel_rfl
example : route p AsyncAtomicWake.atLimit .won = some .done := by kernel_rfl
example : route q atLimit .won = some .deadline := by kernel_rfl
example : route p atLimit .early = some .noMatch := by kernel_rfl
example : route q atLimit .expiredFirst = some .noMatch := by kernel_rfl
example : timely atLimit = some false := reached.2
example : timely AsyncAtomicWake.atLimit = some true := earlier.2
example : (resolve .early AsyncAtomicRace.clear).map (·.2.events) =
    some [AsyncAtomicExpiry.signal 1] := by kernel_rfl
example : (resolve .expiredFirst AsyncAtomicRace.clear).map (·.2.events) =
    some [AsyncAtomicExpiry.signal 1] := by kernel_rfl
example : (resolve .won AsyncAtomicRace.clear).map (·.2.events) =
    some [AsyncAtomicRace.sent 1] := by kernel_rfl
example : (finalMail atLimit .won .deadline).buffered = [notifiedText] := rfl
example : (finalMail atLimit .early .noMatch).received = [] := rfl
example : (finalMail atLimit .expiredFirst .noMatch).buffered.length = 2 := rfl
example : (finalMail AsyncAtomicWake.atLimit .won .done).received.length = 2 := rfl
#guard test (program false) == true
#guard test (program true) true == true
#guard test (program false (n := "0")) == false
#guard test (program true (status := "timed-out")) == false
#guard test (program true (suffixStatus := "timed-out")) == false
#guard test (program true (repeatCheck := false)) == false
#guard test (program false (count := "1")) == false
#guard test (program false (testOp := "<<")) == false
#guard test (program false (testOp := ">=")) == false
#guard test (program false (testOp := "<=")) == false
#guard test (program true (arg := "1")) == false
#guard test (program true (delay := "1000")) == false
#guard test (program true (delay := "${UNKNOWN}")) == false
#guard test (program true (mark := "${TIMEOUT}")) == false
#guard test (program false (limit := "small")) == false
#guard test (program true (bridge := "\n")) == false
#guard test (program true (msg := "unpark")) == false
#guard test (program false (clock := "now")) == false
#guard test (program true (cap := "8")) == false
#guard test (program true (finish := "ignore")) == false
#guard test (program false (pause := "")) == false
#guard test (program false (release := "exit")) == false
#guard test (program false ++ ";") == false


end JsProof.Test262.AsyncAtomicWoken.Tests

#print axioms JsProof.Test262.AsyncAtomicWoken.Order
#print axioms JsProof.Test262.AsyncAtomicWoken.Order.atPlace
#print axioms JsProof.Test262.AsyncAtomicWoken.Order.count
#print axioms JsProof.Test262.AsyncAtomicWoken.Order.status
#print axioms JsProof.Test262.AsyncAtomicWoken.Order.effect
#print axioms JsProof.Test262.AsyncAtomicWoken.notify
#print axioms JsProof.Test262.AsyncAtomicWoken.resolve
#print axioms JsProof.Test262.AsyncAtomicWoken.Linear
#print axioms JsProof.Test262.AsyncAtomicWoken.won
#print axioms JsProof.Test262.AsyncAtomicWoken.empty
#print axioms JsProof.Test262.AsyncAtomicWoken.linear
#print axioms JsProof.Test262.AsyncAtomicWoken.Linear.stale
#print axioms JsProof.Test262.AsyncAtomicWoken.Linear.unique
#print axioms JsProof.Test262.AsyncAtomicWoken.limit
#print axioms JsProof.Test262.AsyncAtomicWoken.finite
#print axioms JsProof.Test262.AsyncAtomicWoken.timely
#print axioms JsProof.Test262.AsyncAtomicWoken.under
#print axioms JsProof.Test262.AsyncAtomicWoken.compare
#print axioms JsProof.Test262.AsyncAtomicWoken.natural
#print axioms JsProof.Test262.AsyncAtomicWoken.edge
#print axioms JsProof.Test262.AsyncAtomicWoken.atLimit
#print axioms JsProof.Test262.AsyncAtomicWoken.reached
#print axioms JsProof.Test262.AsyncAtomicWoken.earlier
#print axioms JsProof.Test262.AsyncAtomicWoken.reports
#print axioms JsProof.Test262.AsyncAtomicWoken.truthy
#print axioms JsProof.Test262.AsyncAtomicWoken.readable
#print axioms JsProof.Test262.AsyncAtomicWoken.deliver
#print axioms JsProof.Test262.AsyncAtomicWoken.delivery
#print axioms JsProof.Test262.AsyncAtomicWoken.targeted
#print axioms JsProof.Test262.AsyncAtomicWoken.Finished
#print axioms JsProof.Test262.AsyncAtomicWoken.finished
#print axioms JsProof.Test262.AsyncAtomicWoken.Finished.duplicate
#print axioms JsProof.Test262.AsyncAtomicWoken.interrupted
#print axioms JsProof.Test262.AsyncAtomicWoken.Program
#print axioms JsProof.Test262.AsyncAtomicWoken.observed
#print axioms JsProof.Test262.AsyncAtomicWoken.probes
#print axioms JsProof.Test262.AsyncAtomicWoken.Branch
#print axioms JsProof.Test262.AsyncAtomicWoken.Branch.outcome
#print axioms JsProof.Test262.AsyncAtomicWoken.Branch.checks
#print axioms JsProof.Test262.AsyncAtomicWoken.classify
#print axioms JsProof.Test262.AsyncAtomicWoken.route
#print axioms JsProof.Test262.AsyncAtomicWoken.Admitted
#print axioms JsProof.Test262.AsyncAtomicWoken.classified
#print axioms JsProof.Test262.AsyncAtomicWoken.success_iff
#print axioms JsProof.Test262.AsyncAtomicWoken.failure_iff
#print axioms JsProof.Test262.AsyncAtomicWoken.readOut
#print axioms JsProof.Test262.AsyncAtomicWoken.buffered
#print axioms JsProof.Test262.AsyncAtomicWoken.ready
#print axioms JsProof.Test262.AsyncAtomicWoken.traffic
#print axioms JsProof.Test262.AsyncAtomicWoken.finalMail
#print axioms JsProof.Test262.AsyncAtomicWoken.posted
#print axioms JsProof.Test262.AsyncAtomicWoken.accounted
#print axioms JsProof.Test262.AsyncAtomicWoken.chain
#print axioms JsProof.Test262.AsyncAtomicWoken.Parent
#print axioms JsProof.Test262.AsyncAtomicWoken.parent
#print axioms JsProof.Test262.AsyncAtomicWoken.Observed
#print axioms JsProof.Test262.AsyncAtomicWoken.run
#print axioms JsProof.Test262.AsyncAtomicWoken.Runs
#print axioms JsProof.Test262.AsyncAtomicWoken.run_iff
#print axioms JsProof.Test262.AsyncAtomicWoken.Runs.exact
#print axioms JsProof.Test262.AsyncAtomicWoken.Runs.orders
#print axioms JsProof.Test262.AsyncAtomicWoken.Observed.reports_iff
#print axioms JsProof.Test262.AsyncAtomicWoken.execute
#print axioms JsProof.Test262.AsyncAtomicWoken.scheduled
#print axioms JsProof.Test262.AsyncAtomicWoken.Runs.timeline
#print axioms JsProof.Test262.AsyncAtomicWoken.part
#print axioms JsProof.Test262.AsyncAtomicWoken.Scanner.ordinary
#print axioms JsProof.Test262.AsyncAtomicWoken.Scanner.scan
#print axioms JsProof.Test262.AsyncAtomicWoken.Scanner.Scanned
#print axioms JsProof.Test262.AsyncAtomicWoken.Scanner.scan_sound
#print axioms JsProof.Test262.AsyncAtomicWoken.lex
#print axioms JsProof.Test262.AsyncAtomicWoken.scanned
#print axioms JsProof.Test262.AsyncAtomicWoken.substText
#print axioms JsProof.Test262.AsyncAtomicWoken.expandedDigits
#print axioms JsProof.Test262.AsyncAtomicWoken.expand
#print axioms JsProof.Test262.AsyncAtomicWoken.Expanded
#print axioms JsProof.Test262.AsyncAtomicWoken.expanded
#print axioms JsProof.Test262.AsyncAtomicWoken.startup
#print axioms JsProof.Test262.AsyncAtomicWoken.inspect
#print axioms JsProof.Test262.AsyncAtomicWoken.verify
#print axioms JsProof.Test262.AsyncAtomicWoken.notice
#print axioms JsProof.Test262.AsyncAtomicWoken.compareResult
#print axioms JsProof.Test262.AsyncAtomicWoken.receive
#print axioms JsProof.Test262.AsyncAtomicWoken.continuation
#print axioms JsProof.Test262.AsyncAtomicWoken.linked
#print axioms JsProof.Test262.AsyncAtomicWoken.readProgram
#print axioms JsProof.Test262.AsyncAtomicWoken.parse
#print axioms JsProof.Test262.AsyncAtomicWoken.consumed
#print axioms JsProof.Test262.AsyncAtomicWoken.Spawned
#print axioms JsProof.Test262.AsyncAtomicWoken.generated
#print axioms JsProof.Test262.AsyncAtomicWoken.succeeds
#print axioms JsProof.Test262.AsyncAtomicWoken.check
#print axioms JsProof.Test262.AsyncAtomicWoken.Effects
#print axioms JsProof.Test262.AsyncAtomicWoken.succeeds_iff
#print axioms JsProof.Test262.AsyncAtomicWoken.check_iff
#print axioms JsProof.Test262.AsyncAtomicWoken.Pass
#print axioms JsProof.Test262.AsyncAtomicWoken.pass_both
#print axioms JsProof.Test262.AsyncAtomicWoken.pass_sloppy
#print axioms JsProof.Test262.AsyncAtomicWoken.pass_strict
#print axioms JsProof.Test262.AsyncAtomicWoken.replay
#print axioms JsProof.Test262.AsyncAtomicWoken.Pass.classifies
#print axioms JsProof.Test262.AsyncAtomicWoken.Pass.alternatives
