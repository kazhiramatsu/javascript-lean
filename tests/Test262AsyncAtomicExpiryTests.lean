import Test262AsyncAtomicExpiry
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncAtomicExpiry.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p

def lead :=
  "assert.sameValue(typeof Atomics.waitAsync, 'function', 'The value of `typeof Atomics.waitAsync` is \"function\"');"



def definitions (value := "true") :=
  "const valueOf={valueOf(){return " ++ value ++ ";}};" ++
  "const toPrimitive={[Symbol.toPrimitive](){return true;}};"

def issue (arg : String) (pause := "await ") :=
  "$262.agent.report(" ++ pause ++ "Atomics.waitAsync(i32a,0,0," ++ arg ++ ").value);"

def worker (name actions : String) (value := "true") :=
  definitions value ++ "$262.agent.receiveBroadcast(async(sab)=>{" ++
    "const i32a=new Int32Array(sab);Atomics.add(i32a," ++ name ++ ",1);" ++
    actions ++ "$262.agent.leaving();});"

def exampleText (expected := "timed-out") :=
  lead ++ "const RUNNING=1;$262.agent.start(`" ++ worker "${RUNNING}" (issue "toPrimitive") ++
    "`);const i32a=new Int32Array(new SharedArrayBuffer(Int32Array.BYTES_PER_ELEMENT*4));" ++
    "$262.agent.safeBroadcastAsync(i32a,RUNNING,1).then(async(agentCount)=>{" ++
    "assert.sameValue(agentCount,1,'count');" ++
    "assert.sameValue(await $262.agent.getReportAsync(),'" ++ expected ++ "','expiry');" ++
    "assert.sameValue(Atomics.notify(i32a,0),0,'empty');}).then($DONE,$DONE);"

def inspect (actions : String) (value := "true") :=
  child .cells (GeneratorMeta.ascii (worker "1" actions value))

example : test exampleText true = true := by kernel_rfl
example : test (exampleText "ok") = false := by kernel_rfl
example : test (exampleText ++ "$DONE();") = false := by kernel_rfl
example : inspect (issue "true" ++ issue "valueOf" ++ issue "toPrimitive") =
    some [.direct,.ordinary,.exotic] := by kernel_rfl
example : inspect (issue "true" "") = none := by kernel_rfl
example : inspect (issue "valueOf") "\ntrue" = none := by kernel_rfl
example : inspect (issue "valueOf") "false" = none := by kernel_rfl
example : inspect (issue "undefined") = none := by kernel_rfl

def blank : AtomicNotify.State Unit := ⟨(),fun _ => [],[]⟩

def only := AsyncAtomicNotify.add 3 2 7 blank

example : fire 3 2 8 only = some only := by kernel_rfl
example : fire 4 2 7 only = some only := by kernel_rfl
example : (fire 3 2 7 only).map (fun s => (s.events,s.waiting 2)) =
    some ([.resolve 7 expired],[]) := by kernel_rfl
example : run false ⟨.cells,[],[],⟨.one,0⟩⟩ = none := by kernel_rfl
example : run false ⟨.words,[.ordinary],[expired],⟨.one,1⟩⟩ = none := by kernel_rfl
example : run true ⟨.words,[.ordinary],[expired],⟨.one,0⟩⟩ = some [expired] := by kernel_rfl


end JsProof.Test262.AsyncAtomicExpiry.Tests

#print axioms JsProof.Test262.AsyncAtomicExpiry.Arg
#print axioms JsProof.Test262.AsyncAtomicExpiry.Invocation
#print axioms JsProof.Test262.AsyncAtomicExpiry.Realm
#print axioms JsProof.Test262.AsyncAtomicExpiry.prototypes
#print axioms JsProof.Test262.AsyncAtomicExpiry.base
#print axioms JsProof.Test262.AsyncAtomicExpiry.Linked
#print axioms JsProof.Test262.AsyncAtomicExpiry.Arg.input
#print axioms JsProof.Test262.AsyncAtomicExpiry.Arg.calls
#print axioms JsProof.Test262.AsyncAtomicExpiry.record
#print axioms JsProof.Test262.AsyncAtomicExpiry.noGetter
#print axioms JsProof.Test262.AsyncAtomicExpiry.callable
#print axioms JsProof.Test262.AsyncAtomicExpiry.invoke
#print axioms JsProof.Test262.AsyncAtomicExpiry.ops
#print axioms JsProof.Test262.AsyncAtomicExpiry.converted
#print axioms JsProof.Test262.AsyncAtomicExpiry.linked
#print axioms JsProof.Test262.AsyncAtomicExpiry.waited
#print axioms JsProof.Test262.AsyncAtomicExpiry.expired
#print axioms JsProof.Test262.AsyncAtomicExpiry.signal
#print axioms JsProof.Test262.AsyncAtomicExpiry.fire
#print axioms JsProof.Test262.AsyncAtomicExpiry.extends_timer
#print axioms JsProof.Test262.AsyncAtomicExpiry.registers
#print axioms JsProof.Test262.AsyncAtomicExpiry.stale
#print axioms JsProof.Test262.AsyncAtomicExpiry.Expired
#print axioms JsProof.Test262.AsyncAtomicExpiry.expires
#print axioms JsProof.Test262.AsyncAtomicExpiry.Expired.once
#print axioms JsProof.Test262.AsyncAtomicExpiry.Expired.unique
#print axioms JsProof.Test262.AsyncAtomicExpiry.released
#print axioms JsProof.Test262.AsyncAtomicExpiry.Thread
#print axioms JsProof.Test262.AsyncAtomicExpiry.Valid
#print axioms JsProof.Test262.AsyncAtomicExpiry.Pending
#print axioms JsProof.Test262.AsyncAtomicExpiry.Pending.access
#print axioms JsProof.Test262.AsyncAtomicExpiry.Round
#print axioms JsProof.Test262.AsyncAtomicExpiry.round
#print axioms JsProof.Test262.AsyncAtomicExpiry.Round.effect
#print axioms JsProof.Test262.AsyncAtomicExpiry.outputs
#print axioms JsProof.Test262.AsyncAtomicExpiry.history
#print axioms JsProof.Test262.AsyncAtomicExpiry.Chain
#print axioms JsProof.Test262.AsyncAtomicExpiry.chain
#print axioms JsProof.Test262.AsyncAtomicExpiry.Summary
#print axioms JsProof.Test262.AsyncAtomicExpiry.Chain.result
#print axioms JsProof.Test262.AsyncAtomicExpiry.sameThread
#print axioms JsProof.Test262.AsyncAtomicExpiry.Round.unique
#print axioms JsProof.Test262.AsyncAtomicExpiry.Chain.unique
#print axioms JsProof.Test262.AsyncAtomicExpiry.launch
#print axioms JsProof.Test262.AsyncAtomicExpiry.launched
#print axioms JsProof.Test262.AsyncAtomicExpiry.Chain.occurrence
#print axioms JsProof.Test262.AsyncAtomicExpiry.Chain.converted
#print axioms JsProof.Test262.AsyncAtomicExpiry.FinishedWorker
#print axioms JsProof.Test262.AsyncAtomicExpiry.finishes
#print axioms JsProof.Test262.AsyncAtomicExpiry.FinishedWorker.vacant
#print axioms JsProof.Test262.AsyncAtomicExpiry.Program
#print axioms JsProof.Test262.AsyncAtomicExpiry.run
#print axioms JsProof.Test262.AsyncAtomicExpiry.Worker
#print axioms JsProof.Test262.AsyncAtomicExpiry.worker_iff
#print axioms JsProof.Test262.AsyncAtomicExpiry.Runs
#print axioms JsProof.Test262.AsyncAtomicExpiry.run_iff
#print axioms JsProof.Test262.AsyncAtomicExpiry.accesses
#print axioms JsProof.Test262.AsyncAtomicExpiry.memory
#print axioms JsProof.Test262.AsyncAtomicExpiry.merged
#print axioms JsProof.Test262.AsyncAtomicExpiry.Runs.representative
#print axioms JsProof.Test262.AsyncAtomicExpiry.truthy
#print axioms JsProof.Test262.AsyncAtomicExpiry.Observed
#print axioms JsProof.Test262.AsyncAtomicExpiry.Runs.observed
#print axioms JsProof.Test262.AsyncAtomicExpiry.lex
#print axioms JsProof.Test262.AsyncAtomicExpiry.declare
#print axioms JsProof.Test262.AsyncAtomicExpiry.item
#print axioms JsProof.Test262.AsyncAtomicExpiry.items
#print axioms JsProof.Test262.AsyncAtomicExpiry.receive
#print axioms JsProof.Test262.AsyncAtomicExpiry.child
#print axioms JsProof.Test262.AsyncAtomicExpiry.checked
#print axioms JsProof.Test262.AsyncAtomicExpiry.continuation
#print axioms JsProof.Test262.AsyncAtomicExpiry.boundParent
#print axioms JsProof.Test262.AsyncAtomicExpiry.header
#print axioms JsProof.Test262.AsyncAtomicExpiry.readProgram
#print axioms JsProof.Test262.AsyncAtomicExpiry.parse
#print axioms JsProof.Test262.AsyncAtomicExpiry.consumed
#print axioms JsProof.Test262.AsyncAtomicExpiry.Spawned
#print axioms JsProof.Test262.AsyncAtomicExpiry.generated
#print axioms JsProof.Test262.AsyncAtomicExpiry.succeeds
#print axioms JsProof.Test262.AsyncAtomicExpiry.check
#print axioms JsProof.Test262.AsyncAtomicExpiry.Effects
#print axioms JsProof.Test262.AsyncAtomicExpiry.succeeds_iff
#print axioms JsProof.Test262.AsyncAtomicExpiry.check_iff
#print axioms JsProof.Test262.AsyncAtomicExpiry.Pass
#print axioms JsProof.Test262.AsyncAtomicExpiry.pass_both
#print axioms JsProof.Test262.AsyncAtomicExpiry.pass_sloppy
#print axioms JsProof.Test262.AsyncAtomicExpiry.pass_strict
#print axioms JsProof.Test262.AsyncAtomicExpiry.replay
#print axioms JsProof.Test262.AsyncAtomicExpiry.Pass.observes
#print axioms JsProof.Test262.AsyncAtomicExpiry.Pass.extension
#print axioms JsProof.Test262.AsyncAtomicExpiry.Pass.witness
