import Test262AtomicSleep
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicSleep.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p




open AsyncAtomicWake (Mutation atLimit tooSoon lower_edge short_edge branch)

def pause := "$262.agent."
def program (op := "") (view := "i32a") (ctor := "Int32Array") (suf := "") :=
  "const RUNNING=1;const TIMEOUT=$262.agent.timeouts.small;" ++
  "const " ++ view ++ "=new " ++ ctor ++ "(new SharedArrayBuffer(" ++ ctor ++
  ".BYTES_PER_ELEMENT*4));" ++ pause ++ "start(`" ++ pause ++ "receiveBroadcast(function(sab){" ++
  "const " ++ view ++ "=new " ++ ctor ++ "(sab);Atomics.add(" ++ view ++ ",${RUNNING},1" ++ suf ++ ");" ++
  "const before=" ++ pause ++ "monotonicNow();const unpark=Atomics.wait(" ++ view ++ ",0,0" ++ suf ++
  ",${TIMEOUT});const duration=" ++ pause ++ "monotonicNow()-before;" ++ pause ++ "report(duration);" ++
  pause ++ "report(unpark);" ++ pause ++ "leaving();});`);" ++ pause ++ "safeBroadcast(" ++ view ++ ");" ++
  pause ++ "waitUntil(" ++ view ++ ",RUNNING,1" ++ suf ++ ");" ++ pause ++ "tryYield();" ++ op ++
  "const lapse=" ++ pause ++ "getReport();assert(lapse>=TIMEOUT,'delta');" ++
  "assert.sameValue(" ++ pause ++ "getReport(),'timed-out','returned');" ++
  "assert.sameValue(Atomics.notify(" ++ view ++ ",0),0,'left');"

def large (op : String) := program op "i64a" "BigInt64Array" "n"
def p : Program := ⟨.cells,some .add,AsyncAtomicExpiry.expired,0⟩

example : check p = true := by kernel_rfl
example : branch atLimit (status p.op .asleep) = .passed := by kernel_rfl
example : branch atLimit (status p.op .beforeWait) = .wrongStatus := by kernel_rfl
example : branch tooSoon (status p.op .asleep) = .tooShort := by kernel_rfl
example : branch tooSoon (status p.op .beforeWait) = .tooShort := by kernel_rfl
example : branch atLimit (status (some .band) .beforeWait) = .passed := by kernel_rfl
example : result (some .sub) = -1 := by kernel_rfl
example : result (some .store) = 1118481 := by kernel_rfl
example : replyValue .store = 1118481 := by kernel_rfl
example : Mutation.compare.answer = 0 := by kernel_rfl
example : atLimit.lapse = some true := lower_edge.2
example : tooSoon.lapse = some false := short_edge.2
example : Mutation.compare.arguments .words = [.word "0n",.comma,.word "1n"] := by kernel_rfl
#guard test (program "") == true
#guard test (program "Atomics.add(i32a,0,1);") true == true
#guard test (program "Atomics.and(i32a,0,1);") == true
#guard test (program "Atomics.sub(i32a,0,1);") == true
#guard test (program "Atomics.store(i32a,0,0x111111);") == true
#guard test (large "Atomics.store(i64a,0,0x111111n);") true == true
#guard test (large "Atomics.compareExchange(i64a,0,0n,1n);") == true
#guard test (large "Atomics.exchange(i64a,0,1n);") == true
#guard test (large "Atomics.or(i64a,0,1n);") == true
#guard test (large "Atomics.xor(i64a,0,1n);") == true
#guard test (large "Atomics.compareExchange(i64a,0,1n,0n);") == false
#guard test (large "Atomics.store(i64a,0,0x111111);") == false
#guard test (large "Atomics.store(i64a,0,0x111111n0);") == false
#guard test (large "Atomics.xor(i64a,0,1);") == false
#guard test (program "Atomics.and(i32a,1,1);") == false
#guard test (program "Atomics.exchange(i32a,0,0);") == false
#guard test (program "Atomics.store(i32a,0,0x1111111);") == false
#guard test (program "Atomics.notify(i32a,0);") == false
#guard test (program "Atomics.add(i32a,0,1);Atomics.sub(i32a,0,1);") == false

#guard !test (program "Atomics.store(i32a,0,0b1010);")
#guard !test (large "Atomics.store(i64a,0,10n);")
#guard !test (large "Atomics.store(i64a,0,0x111111nextra);")
#guard !test (program "Atomics.store(i32a,0,0x111111);junk();")

def bad (prior edited : String) :=
  let changed := (program "").replace prior edited
  program "" != changed && !test changed

#guard bad "getReport();" "getReportAsync();"
#guard bad "timeouts.small" "timeouts.long"
#guard bad ">=TIMEOUT" ">TIMEOUT"
#guard bad ">=TIMEOUT" ">=200"
#guard bad "timed-out" "not-equal"
#guard bad "0,'left'" "1,'left'"
#guard bad "wait(i32a" "waitAsync(i32a"
#guard bad "waitUntil" "tryYield"
#guard bad "BYTES_PER_ELEMENT*4" "BYTES_PER_ELEMENT*2"
#guard bad "report(duration)" "report(unpark)"
#guard bad "report(unpark)" "report(duration)"
#guard bad "monotonicNow" "now"
#guard bad "function(sab)" "async function(sab)"
#guard bad "tryYield();" "tryYield();x();"
#guard bad "${RUNNING}" "${TIMEOUT}"
#guard bad "${TIMEOUT}" "${RUNNING}"
#guard bad "leaving();" "leaving();x();"
#guard bad "leaving();" "leaving();${missing}"
#guard bad "wait(i32a,0,0" "wait(i32a,0,1"
#guard bad "wait(i32a,0,0" "wait(i32a,1,0"
#guard bad "agent.start" "agent.end"
#guard bad "const before" "var before"

#print axioms JsProof.Test262.AtomicSleep.mismatchDecidable


end JsProof.Test262.AtomicSleep.Tests

#print axioms JsProof.Test262.AtomicSleep.hexWord
#print axioms JsProof.Test262.AtomicSleep.hex_value
#print axioms JsProof.Test262.AtomicSleep.step
#print axioms JsProof.Test262.AtomicSleep.value
#print axioms JsProof.Test262.AtomicSleep.replyValue
#print axioms JsProof.Test262.AtomicSleep.entry
#print axioms JsProof.Test262.AtomicSleep.checked
#print axioms JsProof.Test262.AtomicSleep.writes
#print axioms JsProof.Test262.AtomicSleep.result
#print axioms JsProof.Test262.AtomicSleep.bytesAfter
#print axioms JsProof.Test262.AtomicSleep.decoded
#print axioms JsProof.Test262.AtomicSleep.changed_iff
#print axioms JsProof.Test262.AtomicSleep.observed
#print axioms JsProof.Test262.AtomicSleep.mismatch
#print axioms JsProof.Test262.AtomicSleep.mismatch_iff
#print axioms JsProof.Test262.AtomicSleep.early
#print axioms JsProof.Test262.AtomicSleep.enrols
#print axioms JsProof.Test262.AtomicSleep.status
#print axioms JsProof.Test262.AtomicSleep.same_outcome
#print axioms JsProof.Test262.AtomicSleep.timeout_iff
#print axioms JsProof.Test262.AtomicSleep.written
#print axioms JsProof.Test262.AtomicSleep.writes_sc
#print axioms JsProof.Test262.AtomicSleep.dataLog
#print axioms JsProof.Test262.AtomicSleep.seen
#print axioms JsProof.Test262.AtomicSleep.interpreted
#print axioms JsProof.Test262.AtomicSleep.logged
#print axioms JsProof.Test262.AtomicSleep.serial
#print axioms JsProof.Test262.AtomicSleep.issue
#print axioms JsProof.Test262.AtomicSleep.changed
#print axioms JsProof.Test262.AtomicSleep.issue.read
#print axioms JsProof.Test262.AtomicSleep.park
#print axioms JsProof.Test262.AtomicSleep.parked
#print axioms JsProof.Test262.AtomicSleep.issue.held
#print axioms JsProof.Test262.AtomicSleep.issue.silent
#print axioms JsProof.Test262.AtomicSleep.Timeout
#print axioms JsProof.Test262.AtomicSleep.expires
#print axioms JsProof.Test262.AtomicSleep.Timeout.edition
#print axioms JsProof.Test262.AtomicSleep.Wait
#print axioms JsProof.Test262.AtomicSleep.Wait.frame
#print axioms JsProof.Test262.AtomicSleep.Wait.during
#print axioms JsProof.Test262.AtomicSleep.Wait.answer
#print axioms JsProof.Test262.AtomicSleep.Wait.nonSpurious
#print axioms JsProof.Test262.AtomicSleep.simulate
#print axioms JsProof.Test262.AtomicSleep.spins
#print axioms JsProof.Test262.AtomicSleep.spun
#print axioms JsProof.Test262.AtomicSleep.syncOrder
#print axioms JsProof.Test262.AtomicSleep.order
#print axioms JsProof.Test262.AtomicSleep.cancelOne
#print axioms JsProof.Test262.AtomicSleep.single_load
#print axioms JsProof.Test262.AtomicSleep.merged
#print axioms JsProof.Test262.AtomicSleep.Physical
#print axioms JsProof.Test262.AtomicSleep.physical
#print axioms JsProof.Test262.AtomicSleep.access
#print axioms JsProof.Test262.AtomicSleep.Completion
#print axioms JsProof.Test262.AtomicSleep.completion
#print axioms JsProof.Test262.AtomicSleep.checks
#print axioms JsProof.Test262.AtomicSleep.Parent
#print axioms JsProof.Test262.AtomicSleep.parent
#print axioms JsProof.Test262.AtomicSleep.Parent.exact
#print axioms JsProof.Test262.AtomicSleep.Parent.unique
#print axioms JsProof.Test262.AtomicSleep.Program
#print axioms JsProof.Test262.AtomicSleep.decideRoute
#print axioms JsProof.Test262.AtomicSleep.classify
#print axioms JsProof.Test262.AtomicSleep.Observation
#print axioms JsProof.Test262.AtomicSleep.run
#print axioms JsProof.Test262.AtomicSleep.Runs
#print axioms JsProof.Test262.AtomicSleep.zero
#print axioms JsProof.Test262.AtomicSleep.run_iff
#print axioms JsProof.Test262.AtomicSleep.Observation.unique
#print axioms JsProof.Test262.AtomicSleep.Observation.enqueued
#print axioms JsProof.Test262.AtomicSleep.Runs.success_iff
#print axioms JsProof.Test262.AtomicSleep.Runs.all_schedules
#print axioms JsProof.Test262.AtomicSleep.Runs.timed
#print axioms JsProof.Test262.AtomicSleep.Runs.changed_first
#print axioms JsProof.Test262.AtomicSleep.Observation.wait_result
#print axioms JsProof.Test262.AtomicSleep.Observation.sites
#print axioms JsProof.Test262.AtomicSleep.Contrast
#print axioms JsProof.Test262.AtomicSleep.Runs.contrast
#print axioms JsProof.Test262.AtomicSleep.part
#print axioms JsProof.Test262.AtomicSleep.Scanner.ordinary
#print axioms JsProof.Test262.AtomicSleep.Scanner.scan
#print axioms JsProof.Test262.AtomicSleep.Scanner.Scanned
#print axioms JsProof.Test262.AtomicSleep.Scanner.scan_sound
#print axioms JsProof.Test262.AtomicSleep.lex
#print axioms JsProof.Test262.AtomicSleep.scanned
#print axioms JsProof.Test262.AtomicSleep.startup
#print axioms JsProof.Test262.AtomicSleep.inspect
#print axioms JsProof.Test262.AtomicSleep.verify
#print axioms JsProof.Test262.AtomicSleep.args
#print axioms JsProof.Test262.AtomicSleep.changeAtZero
#print axioms JsProof.Test262.AtomicSleep.comparisons
#print axioms JsProof.Test262.AtomicSleep.continuation
#print axioms JsProof.Test262.AtomicSleep.linked
#print axioms JsProof.Test262.AtomicSleep.readProgram
#print axioms JsProof.Test262.AtomicSleep.parse
#print axioms JsProof.Test262.AtomicSleep.consumed
#print axioms JsProof.Test262.AtomicSleep.Spawned
#print axioms JsProof.Test262.AtomicSleep.generated
#print axioms JsProof.Test262.AtomicSleep.succeeds
#print axioms JsProof.Test262.AtomicSleep.check
#print axioms JsProof.Test262.AtomicSleep.Effects
#print axioms JsProof.Test262.AtomicSleep.succeeds_iff
#print axioms JsProof.Test262.AtomicSleep.check_iff
#print axioms JsProof.Test262.AtomicSleep.Diagnostic2023
#print axioms JsProof.Test262.AtomicSleep.pass_both
#print axioms JsProof.Test262.AtomicSleep.pass_sloppy
#print axioms JsProof.Test262.AtomicSleep.pass_strict
#print axioms JsProof.Test262.AtomicSleep.replay
#print axioms JsProof.Test262.AtomicSleep.Diagnostic2023.scenarios
