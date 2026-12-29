import Test262AsyncAtomicDeadline
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AsyncAtomicDeadline.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p

def lead :=
  "assert.sameValue(typeof Atomics.waitAsync, 'function', 'The value of `typeof Atomics.waitAsync` is \"function\"');"


open AsyncAtomicNotify (WaitState)
open AsyncAtomicImmediate (failedResult unitResult)

def setup (n : String) (buffer := "SharedArrayBuffer") :=
  lead ++ "const i32a=new Int32Array(new " ++ buffer ++ "(Int32Array.BYTES_PER_ELEMENT*8));" ++
  "let {async,value}=Atomics.waitAsync(i32a,0,0," ++ n ++ ");"

def readings (target := "Promise") :=
  "assert.sameValue(async,true,'The value of `async` is true');" ++
  "assert(value instanceof " ++ target ++
  ",'The result of evaluating `(value instanceof Promise)` is true');" ++
  "assert.sameValue(Object.getPrototypeOf(value),Promise.prototype," ++
  "'Object.getPrototypeOf(value) must return the value of Promise.prototype');"

def thenPair (out := "ok") (report := "()=>$DONE()") (gap := "") :=
  "value.then(outcome" ++ gap ++ "=>{assert.sameValue(outcome,'" ++ out ++
  "','The value of `outcome` is \"ok\"');}).then(" ++ report ++ ",$DONE);"

def incrementCell := "Atomics.add(i32a,0,1);"
def wake (count := "1") := "Atomics.notify(i32a,0," ++ count ++ ");"

def sampleScript (n c : String) (out := "ok") :=
  setup n ++ readings ++ thenPair out ++ incrementCell ++ wake c

example : test (sampleScript "47" "3") = true := by kernel_rfl
example : test (sampleScript "1" "1") true = true := by kernel_rfl
example : test (sampleScript "0" "1") = false := by kernel_rfl
example : test (sampleScript "1" "0") = false := by kernel_rfl
example : test (sampleScript "7" "1" "timed-out") = false := by kernel_rfl
example : test (sampleScript "7" "1" ++ "$DONE();") = false := by kernel_rfl
example : test (setup "5" "ArrayBuffer" ++ readings ++ thenPair ++ incrementCell ++ wake)
    = false := by kernel_rfl
example : test (setup "3" ++ readings "Object" ++ thenPair ++ incrementCell ++ wake)
    = false := by kernel_rfl
example : test (setup "22" ++ readings ++ thenPair ++ wake ++ incrementCell)
    = false := by kernel_rfl
example : test (setup "18" ++ readings ++ thenPair ++ incrementCell) = false := by kernel_rfl
example : test (setup "18" ++ readings ++ thenPair ++ wake) = false := by kernel_rfl
example : test (setup "18" ++ readings ++ thenPair "ok" "$DONE" ++ incrementCell ++ wake)
    = false := by kernel_rfl
example : test (setup "9" ++ readings ++ thenPair "ok" "()\n=>$DONE()" ++ incrementCell ++ wake)
    = false := by kernel_rfl
example : test (setup "2" ++ readings ++ thenPair "ok" "()=>$DONE()" "\n" ++ incrementCell ++ wake)
    = false := by kernel_rfl
example : let s : WaitState Unit := ⟨(),fun _ => [],[]⟩
          expire 0 0 s = some s := by rfl

example : reported failedResult = [failedResult] := by kernel_rfl
example : reported unitResult = [] := by kernel_rfl
example : actions [.timeout,.check,.timeout,.done,.timeout] = [.check,.done] :=
  by kernel_rfl


end JsProof.Test262.AsyncAtomicDeadline.Tests

#print axioms JsProof.Test262.AsyncAtomicDeadline.layout
#print axioms JsProof.Test262.AsyncAtomicDeadline.admits
#print axioms JsProof.Test262.AsyncAtomicDeadline.Finite
#print axioms JsProof.Test262.AsyncAtomicDeadline.finite_iff
#print axioms JsProof.Test262.AsyncAtomicDeadline.Finite.waits
#print axioms JsProof.Test262.AsyncAtomicDeadline.increment
#print axioms JsProof.Test262.AsyncAtomicDeadline.access
#print axioms JsProof.Test262.AsyncAtomicDeadline.written
#print axioms JsProof.Test262.AsyncAtomicDeadline.memory
#print axioms JsProof.Test262.AsyncAtomicDeadline.outside
#print axioms JsProof.Test262.AsyncAtomicDeadline.promisePrototype
#print axioms JsProof.Test262.AsyncAtomicDeadline.constructorId
#print axioms JsProof.Test262.AsyncAtomicDeadline.prototypes
#print axioms JsProof.Test262.AsyncAtomicDeadline.setup
#print axioms JsProof.Test262.AsyncAtomicDeadline.exposed
#print axioms JsProof.Test262.AsyncAtomicDeadline.realm
#print axioms JsProof.Test262.AsyncAtomicDeadline.present
#print axioms JsProof.Test262.AsyncAtomicDeadline.inherited
#print axioms JsProof.Test262.AsyncAtomicDeadline.prototype
#print axioms JsProof.Test262.AsyncAtomicDeadline.destructured
#print axioms JsProof.Test262.AsyncAtomicDeadline.notified
#print axioms JsProof.Test262.AsyncAtomicDeadline.selected
#print axioms JsProof.Test262.AsyncAtomicDeadline.completed
#print axioms JsProof.Test262.AsyncAtomicDeadline.expire
#print axioms JsProof.Test262.AsyncAtomicDeadline.cancelled
#print axioms JsProof.Test262.AsyncAtomicDeadline.live
#print axioms JsProof.Test262.AsyncAtomicDeadline.Task
#print axioms JsProof.Test262.AsyncAtomicDeadline.reported
#print axioms JsProof.Test262.AsyncAtomicDeadline.State
#print axioms JsProof.Test262.AsyncAtomicDeadline.drain
#print axioms JsProof.Test262.AsyncAtomicDeadline.actions
#print axioms JsProof.Test262.AsyncAtomicDeadline.invisible
#print axioms JsProof.Test262.AsyncAtomicDeadline.Reactions
#print axioms JsProof.Test262.AsyncAtomicDeadline.scheduled
#print axioms JsProof.Test262.AsyncAtomicDeadline.reported_iff
#print axioms JsProof.Test262.AsyncAtomicDeadline.Reactions.once
#print axioms JsProof.Test262.AsyncAtomicDeadline.Program
#print axioms JsProof.Test262.AsyncAtomicDeadline.Program.checks
#print axioms JsProof.Test262.AsyncAtomicDeadline.Program.allowed
#print axioms JsProof.Test262.AsyncAtomicDeadline.Supported
#print axioms JsProof.Test262.AsyncAtomicDeadline.support_iff
#print axioms JsProof.Test262.AsyncAtomicDeadline.Checkpoint
#print axioms JsProof.Test262.AsyncAtomicDeadline.launch
#print axioms JsProof.Test262.AsyncAtomicDeadline.Called
#print axioms JsProof.Test262.AsyncAtomicDeadline.Supported.total
#print axioms JsProof.Test262.AsyncAtomicDeadline.run
#print axioms JsProof.Test262.AsyncAtomicDeadline.Runs
#print axioms JsProof.Test262.AsyncAtomicDeadline.run_iff
#print axioms JsProof.Test262.AsyncAtomicDeadline.Runs.effects
#print axioms JsProof.Test262.AsyncAtomicDeadline.lex
#print axioms JsProof.Test262.AsyncAtomicDeadline.readWait
#print axioms JsProof.Test262.AsyncAtomicDeadline.before
#print axioms JsProof.Test262.AsyncAtomicDeadline.subscribe
#print axioms JsProof.Test262.AsyncAtomicDeadline.readProgram
#print axioms JsProof.Test262.AsyncAtomicDeadline.parse
#print axioms JsProof.Test262.AsyncAtomicDeadline.consumed
#print axioms JsProof.Test262.AsyncAtomicDeadline.succeeds
#print axioms JsProof.Test262.AsyncAtomicDeadline.check
#print axioms JsProof.Test262.AsyncAtomicDeadline.Effects
#print axioms JsProof.Test262.AsyncAtomicDeadline.succeeds_iff
#print axioms JsProof.Test262.AsyncAtomicDeadline.check_iff
#print axioms JsProof.Test262.AsyncAtomicDeadline.Pass
#print axioms JsProof.Test262.AsyncAtomicDeadline.pass_both
#print axioms JsProof.Test262.AsyncAtomicDeadline.pass_sloppy
#print axioms JsProof.Test262.AsyncAtomicDeadline.pass_strict
#print axioms JsProof.Test262.AsyncAtomicDeadline.replay
#print axioms JsProof.Test262.AsyncAtomicDeadline.Pass.observes
