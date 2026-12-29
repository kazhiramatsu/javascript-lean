import Test262AsyncAtomicFast
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncAtomicFast.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p

def lead :=
  "assert.sameValue(typeof Atomics.waitAsync, 'function', 'The value of `typeof Atomics.waitAsync` is \"function\"');"


def worker (decl := "var") (bridge := " ") (op := "waitAsync") (mode := "await ") :=
  "$262.agent.receiveBroadcast(async" ++ bridge ++ "(sab)=>{" ++ decl ++
    " i32a=new Int32Array(sab);Atomics.add(i32a,${RUNNING},1);" ++
    "$262.agent.report(" ++ mode ++ "Atomics." ++ op ++ "(i32a,0,0,-5).value);// n\n" ++
    "$262.agent.leaving();});"

def query (body : String) (count := "1") (pair := false) :=
  let check := "assert.sameValue(await $262.agent.getReportAsync(),'timed-out','reply');"
  lead ++ "const RUNNING=1;$262.agent.start(`" ++ body ++ "`);" ++
    "const i32a=new Int32Array(new SharedArrayBuffer(Int32Array.BYTES_PER_ELEMENT*4));" ++
    "$262.agent.safeBroadcastAsync(i32a,RUNNING,1).then(async(agentCount)=>{" ++
    "assert.sameValue(agentCount," ++ count ++ ",'count');" ++ check ++ (if pair then check else "") ++
    "assert.sameValue(Atomics.notify(i32a,0),0,'empty');}).then($DONE,$DONE);"

example : test (query worker) true = true := by kernel_rfl
example : test (query (worker "const" (mode := ""))) = true := by kernel_rfl
example : test (query (worker (bridge := "\n"))) = false := by kernel_rfl
example : test (query (worker (op := "wait"))) = false := by kernel_rfl
example : test (query worker (pair := true)) = false := by kernel_rfl

def declaration :=
  "const valueOf={valueOf(){return 0;}};" ++
  "const toString={toString(){return '0';}};" ++
  "const toPrimitive={[Symbol.toPrimitive](){return 0;}};"

def issue (word : String) (pause : Bool) :=
  "$262.agent.report(" ++ (if pause then "await " else "") ++
  "Atomics.waitAsync(i64a,0,0n," ++ word ++ ").value);"

def body (defs : String) (commands : String) :=
  defs ++ "$262.agent.receiveBroadcast(async(sab)=>{" ++
    "const i64a=new BigInt64Array(sab);Atomics.add(i64a,1,1n);" ++
    commands ++ "$262.agent.leaving();});"

def invoked (defs commands : String) : Option (List Point) := do
  let script ← child .words (GeneratorMeta.ascii (body defs commands))
  let rs ← batch .words script.context script.actions
  pure (checkpoints 0 rs)

def objectCases (paused : Bool) :=
  issue "valueOf" paused ++ issue "toString" paused ++ issue "toPrimitive" paused

example : invoked declaration (objectCases true ++ objectCases false) =
    some [(2,0),(3,1),(4,2)] := by kernel_rfl
example : invoked "" (issue "null" false ++ issue "false" true) = some [(3,1)] := by kernel_rfl
example : invoked "" (issue "valueOf" true) = none := by kernel_rfl
example : invoked "" (issue "undefined" true) = none := by kernel_rfl
example : invoked "const valueOf={valueOf(){return\n0;}};" (issue "valueOf" true) = none := by kernel_rfl
example : invoked "" (issue "1" true) = none := by kernel_rfl
example : invoked "" (issue "null" true ++ "$262.agent.leaving();") = none := by kernel_rfl
example : run true ⟨.cells,⟨{},[]⟩,[],⟨.omitted,0⟩⟩ = none := by kernel_rfl


end JsProof.Test262.AsyncAtomicFast.Tests

#print axioms JsProof.Test262.AsyncAtomicFast.Parameter
#print axioms JsProof.Test262.AsyncAtomicFast.numeric
#print axioms JsProof.Test262.AsyncAtomicFast.normalized
#print axioms JsProof.Test262.AsyncAtomicFast.normalized_iff
#print axioms JsProof.Test262.AsyncAtomicFast.Report
#print axioms JsProof.Test262.AsyncAtomicFast.query
#print axioms JsProof.Test262.AsyncAtomicFast.runOne
#print axioms JsProof.Test262.AsyncAtomicFast.Accepted
#print axioms JsProof.Test262.AsyncAtomicFast.runOne_iff
#print axioms JsProof.Test262.AsyncAtomicFast.Accepted.exact
#print axioms JsProof.Test262.AsyncAtomicFast.Accepted.unchanged
#print axioms JsProof.Test262.AsyncAtomicFast.Accepted.immediate
#print axioms JsProof.Test262.AsyncAtomicFast.Sent
#print axioms JsProof.Test262.AsyncAtomicFast.Sent.text
#print axioms JsProof.Test262.AsyncAtomicFast.messages
#print axioms JsProof.Test262.AsyncAtomicFast.accesses
#print axioms JsProof.Test262.AsyncAtomicFast.batch
#print axioms JsProof.Test262.AsyncAtomicFast.Batch
#print axioms JsProof.Test262.AsyncAtomicFast.batch_iff
#print axioms JsProof.Test262.AsyncAtomicFast.Batch.occurrence
#print axioms JsProof.Test262.AsyncAtomicFast.Batch.truthy
#print axioms JsProof.Test262.AsyncAtomicFast.Batch.sequence
#print axioms JsProof.Test262.AsyncAtomicFast.Batch.memory
#print axioms JsProof.Test262.AsyncAtomicFast.Batch.shared
#print axioms JsProof.Test262.AsyncAtomicFast.representative
#print axioms JsProof.Test262.AsyncAtomicFast.newlyStarted
#print axioms JsProof.Test262.AsyncAtomicFast.Active
#print axioms JsProof.Test262.AsyncAtomicFast.started
#print axioms JsProof.Test262.AsyncAtomicFast.BeforeSend
#print axioms JsProof.Test262.AsyncAtomicFast.next
#print axioms JsProof.Test262.AsyncAtomicFast.BeforeSend.unique
#print axioms JsProof.Test262.AsyncAtomicFast.Worker
#print axioms JsProof.Test262.AsyncAtomicFast.suspensions
#print axioms JsProof.Test262.AsyncAtomicFast.Left
#print axioms JsProof.Test262.AsyncAtomicFast.worker_total
#print axioms JsProof.Test262.AsyncAtomicFast.Worker.unique
#print axioms JsProof.Test262.AsyncAtomicFast.Worker.ordered
#print axioms JsProof.Test262.AsyncAtomicFast.Rest
#print axioms JsProof.Test262.AsyncAtomicFast.rest_total
#print axioms JsProof.Test262.AsyncAtomicFast.Rest.unique
#print axioms JsProof.Test262.AsyncAtomicFast.waiting
#print axioms JsProof.Test262.AsyncAtomicFast.Receiving
#print axioms JsProof.Test262.AsyncAtomicFast.receives
#print axioms JsProof.Test262.AsyncAtomicFast.Receiving.bound
#print axioms JsProof.Test262.AsyncAtomicFast.Settled
#print axioms JsProof.Test262.AsyncAtomicFast.Reaction
#print axioms JsProof.Test262.AsyncAtomicFast.settle
#print axioms JsProof.Test262.AsyncAtomicFast.Complete
#print axioms JsProof.Test262.AsyncAtomicFast.complete
#print axioms JsProof.Test262.AsyncAtomicFast.finish
#print axioms JsProof.Test262.AsyncAtomicFast.Child
#print axioms JsProof.Test262.AsyncAtomicFast.Program
#print axioms JsProof.Test262.AsyncAtomicFast.run
#print axioms JsProof.Test262.AsyncAtomicFast.Runs
#print axioms JsProof.Test262.AsyncAtomicFast.run_iff
#print axioms JsProof.Test262.AsyncAtomicFast.Observed
#print axioms JsProof.Test262.AsyncAtomicFast.Runs.observed
#print axioms JsProof.Test262.AsyncAtomicFast.lex
#print axioms JsProof.Test262.AsyncAtomicFast.parameter
#print axioms JsProof.Test262.AsyncAtomicFast.item
#print axioms JsProof.Test262.AsyncAtomicFast.items
#print axioms JsProof.Test262.AsyncAtomicFast.receive
#print axioms JsProof.Test262.AsyncAtomicFast.child
#print axioms JsProof.Test262.AsyncAtomicFast.checked
#print axioms JsProof.Test262.AsyncAtomicFast.checks
#print axioms JsProof.Test262.AsyncAtomicFast.continuation
#print axioms JsProof.Test262.AsyncAtomicFast.linked
#print axioms JsProof.Test262.AsyncAtomicFast.header
#print axioms JsProof.Test262.AsyncAtomicFast.readProgram
#print axioms JsProof.Test262.AsyncAtomicFast.parse
#print axioms JsProof.Test262.AsyncAtomicFast.consumed
#print axioms JsProof.Test262.AsyncAtomicFast.Spawned
#print axioms JsProof.Test262.AsyncAtomicFast.generated
#print axioms JsProof.Test262.AsyncAtomicFast.Point
#print axioms JsProof.Test262.AsyncAtomicFast.milestone
#print axioms JsProof.Test262.AsyncAtomicFast.checkpoints
#print axioms JsProof.Test262.AsyncAtomicFast.expected
#print axioms JsProof.Test262.AsyncAtomicFast.Batch.checkpoints
#print axioms JsProof.Test262.AsyncAtomicFast.checkpoint_count
#print axioms JsProof.Test262.AsyncAtomicFast.checkpoint_reached
#print axioms JsProof.Test262.AsyncAtomicFast.succeeds
#print axioms JsProof.Test262.AsyncAtomicFast.check
#print axioms JsProof.Test262.AsyncAtomicFast.Effects
#print axioms JsProof.Test262.AsyncAtomicFast.succeeds_iff
#print axioms JsProof.Test262.AsyncAtomicFast.check_iff
#print axioms JsProof.Test262.AsyncAtomicFast.Pass
#print axioms JsProof.Test262.AsyncAtomicFast.pass_both
#print axioms JsProof.Test262.AsyncAtomicFast.pass_sloppy
#print axioms JsProof.Test262.AsyncAtomicFast.pass_strict
#print axioms JsProof.Test262.AsyncAtomicFast.replay
#print axioms JsProof.Test262.AsyncAtomicFast.Pass.observes
#print axioms JsProof.Test262.AsyncAtomicFast.Pass.extension
#print axioms JsProof.Test262.AsyncAtomicFast.Pass.witness
