import Test262AsyncAtomicImmediate
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncAtomicImmediate.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p

def lead :=
  "assert.sameValue(typeof Atomics.waitAsync, 'function', 'The value of `typeof Atomics.waitAsync` is \"function\"');"

def setup (big := false) (ctor := "SharedArrayBuffer") :=
  let view := if big then "BigInt64Array" else "Int32Array"
  lead ++ "const " ++ (if big then "i64a" else "i32a") ++ " = new " ++ view ++
    "(new " ++ ctor ++ "(" ++ view ++ ".BYTES_PER_ELEMENT * 4));"


def wait (x : String) := "Atomics.waitAsync(i32a,0," ++ x ++ ").value"

def one (answer := "timed-out") :=
  "assert.sameValue(outcome,'" ++ answer ++ "','The value of `outcome` is \"" ++ answer ++ "\"');"

def done := ".then($DONE,$DONE);"

def launchScript (items body : String) (arg := "outcomes") :=
  "Promise.all([" ++ items ++ "]).then(" ++ arg ++ "=>{" ++ body ++ "})"

def single (x : String) (answer := "timed-out") :=
  setup false ++ launchScript (wait x) (one answer) "([outcome])" ++ done

def proofAt (i : String) (expected := "timed-out") :=
  "assert.sameValue(outcomes[" ++ i ++ "],'" ++ expected ++ "','The value of outcomes[" ++ i ++
    "] is \"" ++ expected ++ "\"');"

def storeTest (n expected : String) (result := "not-equal") :=
  setup true ++ launchScript ("Atomics.store(i64a,0," ++ n ++ "),Atomics.waitAsync(i64a,0,0n,0).value,")
    ("assert.sameValue(outcomes[0]," ++ expected ++ ",'The value of outcomes[0] is " ++ expected ++ "');" ++
    proofAt "1" result) ++ done

def triple :=
  setup false ++ "const valueOf={valueOf(){return false;}};" ++
  "const toString={toString(){return '0';}};const toPrimitive={[Symbol.toPrimitive](){return null;}};" ++
  launchScript (wait "0,valueOf" ++ "," ++ wait "0,toString" ++ "," ++ wait "0,toPrimitive" ++ ",")
    (proofAt "1" ++ proofAt "0" ++ proofAt "2") ++ done

example : test (single "0,0") = true := by kernel_rfl
example : test (single "1" "not-equal") true = true := by kernel_rfl
example : test (single "0,undefined") = false := by kernel_rfl
example : test (single "0") = false := by kernel_rfl
example : test (single "1,0") = false := by kernel_rfl
example : test triple true = true := by kernel_rfl
example : test (storeTest "42n" "42n") true = true := by kernel_rfl
example : test (storeTest "42" "42") = false := by kernel_rfl
example : test (storeTest "42n" "42") = false := by kernel_rfl
example : test (storeTest "42n" "42n" "timed-out") = false := by kernel_rfl
example : test (storeTest "42nfoo" "42n") = false := by kernel_rfl
example : test (setup false ++ launchScript (wait "0,null") (proofAt "0") ++ done) = true := by kernel_rfl
example : test (setup false ++ launchScript (wait "0,null") (proofAt "1") ++ done) = false := by kernel_rfl
example : test (setup false ++ launchScript (wait "0,null") "" ++ done) = false := by kernel_rfl
example : test (setup false ++ launchScript "" (proofAt "0") ++ done) = false := by kernel_rfl
example : test (setup false ++ launchScript (wait "0,null" ++ ",,") (proofAt "0") ++ done) = false := by kernel_rfl
example : test (setup false ++ launchScript (wait "0,null") (proofAt "0") "outcomes\n" ++ done) =
    false := by kernel_rfl
example : test (setup false ++ launchScript (wait "0,null") (proofAt "0") ++ ".then($DONE);") =
    false := by kernel_rfl
example : test (setup false ++ launchScript (wait "0,null") (proofAt "0") ++
    ".then($DONE(),$DONE);") = false := by kernel_rfl
example : test (single "1" "not-equal" ++ "$DONE();") = false := by kernel_rfl

def reports (matchBit : Bool) :=
  (perform [.flag true,.flag false] [⟨0,.flag matchBit⟩]).map fun r => r.reports
example : reports true = some [unitResult] := by kernel_rfl
example : reports false = some [failedResult] := by kernel_rfl
example : (perform [] []).isSome = false := by kernel_rfl
example : (collect 1 reserved []).isSome = false := by kernel_rfl
example : (signal reserved).isSome = false := by kernel_rfl


end JsProof.Test262.AsyncAtomicImmediate.Tests

#print axioms JsProof.Test262.AsyncAtomicImmediate.Item
#print axioms JsProof.Test262.AsyncAtomicImmediate.Observation
#print axioms JsProof.Test262.AsyncAtomicImmediate.stored
#print axioms JsProof.Test262.AsyncAtomicImmediate.boxed
#print axioms JsProof.Test262.AsyncAtomicImmediate.write
#print axioms JsProof.Test262.AsyncAtomicImmediate.receive
#print axioms JsProof.Test262.AsyncAtomicImmediate.evaluate
#print axioms JsProof.Test262.AsyncAtomicImmediate.Evaluated
#print axioms JsProof.Test262.AsyncAtomicImmediate.evaluate_iff
#print axioms JsProof.Test262.AsyncAtomicImmediate.Evaluated.valid
#print axioms JsProof.Test262.AsyncAtomicImmediate.Evaluated.response
#print axioms JsProof.Test262.AsyncAtomicImmediate.Sample
#print axioms JsProof.Test262.AsyncAtomicImmediate.gather
#print axioms JsProof.Test262.AsyncAtomicImmediate.Gathered
#print axioms JsProof.Test262.AsyncAtomicImmediate.gather_iff
#print axioms JsProof.Test262.AsyncAtomicImmediate.Gathered.memory
#print axioms JsProof.Test262.AsyncAtomicImmediate.Gathered.size
#print axioms JsProof.Test262.AsyncAtomicImmediate.Gathered.sequential
#print axioms JsProof.Test262.AsyncAtomicImmediate.Work
#print axioms JsProof.Test262.AsyncAtomicImmediate.Ledger
#print axioms JsProof.Test262.AsyncAtomicImmediate.Job
#print axioms JsProof.Test262.AsyncAtomicImmediate.reserved
#print axioms JsProof.Test262.AsyncAtomicImmediate.arrayResult
#print axioms JsProof.Test262.AsyncAtomicImmediate.unitResult
#print axioms JsProof.Test262.AsyncAtomicImmediate.failedResult
#print axioms JsProof.Test262.AsyncAtomicImmediate.entry
#print axioms JsProof.Test262.AsyncAtomicImmediate.push
#print axioms JsProof.Test262.AsyncAtomicImmediate.pushed
#print axioms JsProof.Test262.AsyncAtomicImmediate.push_eq
#print axioms JsProof.Test262.AsyncAtomicImmediate.pushed_keeps
#print axioms JsProof.Test262.AsyncAtomicImmediate.distribute
#print axioms JsProof.Test262.AsyncAtomicImmediate.sequence
#print axioms JsProof.Test262.AsyncAtomicImmediate.Pending
#print axioms JsProof.Test262.AsyncAtomicImmediate.Pending.keeps
#print axioms JsProof.Test262.AsyncAtomicImmediate.pushed_ignored
#print axioms JsProof.Test262.AsyncAtomicImmediate.Extends
#print axioms JsProof.Test262.AsyncAtomicImmediate.distribute_total
#print axioms JsProof.Test262.AsyncAtomicImmediate.listen
#print axioms JsProof.Test262.AsyncAtomicImmediate.launch
#print axioms JsProof.Test262.AsyncAtomicImmediate.Ready
#print axioms JsProof.Test262.AsyncAtomicImmediate.launch_total
#print axioms JsProof.Test262.AsyncAtomicImmediate.launched
#print axioms JsProof.Test262.AsyncAtomicImmediate.shift
#print axioms JsProof.Test262.AsyncAtomicImmediate.collect
#print axioms JsProof.Test262.AsyncAtomicImmediate.During
#print axioms JsProof.Test262.AsyncAtomicImmediate.Collected
#print axioms JsProof.Test262.AsyncAtomicImmediate.release
#print axioms JsProof.Test262.AsyncAtomicImmediate.release_queue
#print axioms JsProof.Test262.AsyncAtomicImmediate.release_keeps
#print axioms JsProof.Test262.AsyncAtomicImmediate.During.later
#print axioms JsProof.Test262.AsyncAtomicImmediate.During.finish
#print axioms JsProof.Test262.AsyncAtomicImmediate.During.collect_all
#print axioms JsProof.Test262.AsyncAtomicImmediate.aggregate
#print axioms JsProof.Test262.AsyncAtomicImmediate.aggregate_order
#print axioms JsProof.Test262.AsyncAtomicImmediate.aggregate_result
#print axioms JsProof.Test262.AsyncAtomicImmediate.Assertion
#print axioms JsProof.Test262.AsyncAtomicImmediate.atIndex
#print axioms JsProof.Test262.AsyncAtomicImmediate.Selected
#print axioms JsProof.Test262.AsyncAtomicImmediate.atIndex_iff
#print axioms JsProof.Test262.AsyncAtomicImmediate.Assertion.check
#print axioms JsProof.Test262.AsyncAtomicImmediate.Verified
#print axioms JsProof.Test262.AsyncAtomicImmediate.verified_iff
#print axioms JsProof.Test262.AsyncAtomicImmediate.asserted
#print axioms JsProof.Test262.AsyncAtomicImmediate.asserted_iff
#print axioms JsProof.Test262.AsyncAtomicImmediate.examine
#print axioms JsProof.Test262.AsyncAtomicImmediate.ResultLog
#print axioms JsProof.Test262.AsyncAtomicImmediate.signal
#print axioms JsProof.Test262.AsyncAtomicImmediate.perform
#print axioms JsProof.Test262.AsyncAtomicImmediate.Delivered
#print axioms JsProof.Test262.AsyncAtomicImmediate.Collected.sends
#print axioms JsProof.Test262.AsyncAtomicImmediate.perform_total
#print axioms JsProof.Test262.AsyncAtomicImmediate.delivered
#print axioms JsProof.Test262.AsyncAtomicImmediate.Delivered.once_iff
#print axioms JsProof.Test262.AsyncAtomicImmediate.Program
#print axioms JsProof.Test262.AsyncAtomicImmediate.Program.total
#print axioms JsProof.Test262.AsyncAtomicImmediate.Sample.values
#print axioms JsProof.Test262.AsyncAtomicImmediate.Gathered.nonempty
#print axioms JsProof.Test262.AsyncAtomicImmediate.Program.enabled
#print axioms JsProof.Test262.AsyncAtomicImmediate.run
#print axioms JsProof.Test262.AsyncAtomicImmediate.Runs
#print axioms JsProof.Test262.AsyncAtomicImmediate.run_iff
#print axioms JsProof.Test262.AsyncAtomicImmediate.Runs.effects
#print axioms JsProof.Test262.AsyncAtomicImmediate.part
#print axioms JsProof.Test262.AsyncAtomicImmediate.lex
#print axioms JsProof.Test262.AsyncAtomicImmediate.scanned
#print axioms JsProof.Test262.AsyncAtomicImmediate.element
#print axioms JsProof.Test262.AsyncAtomicImmediate.elements
#print axioms JsProof.Test262.AsyncAtomicImmediate.argument
#print axioms JsProof.Test262.AsyncAtomicImmediate.claim
#print axioms JsProof.Test262.AsyncAtomicImmediate.claims
#print axioms JsProof.Test262.AsyncAtomicImmediate.readProgram
#print axioms JsProof.Test262.AsyncAtomicImmediate.parse
#print axioms JsProof.Test262.AsyncAtomicImmediate.consumed
#print axioms JsProof.Test262.AsyncAtomicImmediate.succeeds
#print axioms JsProof.Test262.AsyncAtomicImmediate.check
#print axioms JsProof.Test262.AsyncAtomicImmediate.Effects
#print axioms JsProof.Test262.AsyncAtomicImmediate.succeeds_iff
#print axioms JsProof.Test262.AsyncAtomicImmediate.check_iff
#print axioms JsProof.Test262.AsyncAtomicImmediate.Pass
#print axioms JsProof.Test262.AsyncAtomicImmediate.pass_both
#print axioms JsProof.Test262.AsyncAtomicImmediate.pass_sloppy
#print axioms JsProof.Test262.AsyncAtomicImmediate.pass_strict
#print axioms JsProof.Test262.AsyncAtomicImmediate.replay
#print axioms JsProof.Test262.AsyncAtomicImmediate.Pass.observes
