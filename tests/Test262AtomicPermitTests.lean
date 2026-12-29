import Test262AtomicPermit
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option exponentiation.threshold 4096
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicPermit.Tests

def test (s : String) (strict := false) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some p => succeeds strict p





def cells := "const i32a=new Int32Array(new SharedArrayBuffer(Int32Array.BYTES_PER_ELEMENT*4));"
def words := "const i64a=new BigInt64Array(new SharedArrayBuffer(BigInt64Array.BYTES_PER_ELEMENT*4));"
def deny (expr : String) := "assert.throws(TypeError,function(){" ++ expr ++ ";});"
def call32 := "Atomics.wait(i32a,0,0,0)"
def call64 := "Atomics.wait(i64a,0,0n,0)"
def small := cells ++ deny call32
def large := words ++ deny call64

#guard test small
#guard test large
#guard test small true
#guard test large true
#guard test (cells ++ "assert.throws(TypeError,()=>{" ++ call32 ++ ";});")
#guard !test (cells ++ deny call64)
#guard !test (words ++ deny call32)
#guard !test (small.replace "Int32Array" "Uint32Array")
#guard !test (large.replace "BigInt64Array" "BigUint64Array")
#guard !test (small.replace "SharedArrayBuffer" "ArrayBuffer")
#guard !test (large.replace "*4" "*8")
#guard !test (small.replace "i32a,0" "i32a,1")
#guard !test (large.replace "0n" "0")
#guard !test (small.replace "0,0,0" "0,0n,0")
#guard !test (large.replace "0n,0" "0n,0n")
#guard !test (large.replace "0n,0" "0n,Symbol()")
#guard !test (small.replace "0,0,0" "0,0,1")
#guard !test (small.replace "0,0,0" "0,0")
#guard !test (small.replace "0,0,0" "Symbol(),0,0")
#guard !test (large.replace "Atomics.wait" "Atomics.waitAsync")
#guard !test (small.replace "Atomics.wait" "Atomics.notify")
#guard !test (small.replace "TypeError" "RangeError")
#guard !test (large.replace "TypeError" "Test262Error")
#guard !test (large.replace "function()" "function(i64a)")
#guard !test (large ++ deny call64)
#guard !test (small ++ "Atomics.wait=0;")
#guard !test (small.replace "0);}" "0);other();}")
#guard !test ("const TypeError=RangeError;" ++ large)
#guard !test cells

example : test small true = true := by kernel_rfl
example : test large = true := by kernel_rfl
example : run true ⟨false,.rangeError⟩ = none := by kernel_rfl
example : run false ⟨true,.typeError⟩ = some 1 := by kernel_rfl

def later : AtomicWaitGate.Resume Nat := fun _ n => (.ok 7,n+10)
def record : AtomicWaitGate.Record Nat := fun n _ => n+1

example : execute false (layout true) .none (call true) record later 2 =
    (.error .typeError,5) := by kernel_rfl
example : execute true (layout true) .none (call true) record later 2 =
    (.ok 7,15) := by kernel_rfl
example : execute false (layout false) .none ⟨.natural 0,.wait true (.natural 0) (.natural 0)⟩
    record later 2 = (.ok 7,15) := by kernel_rfl
example : execute false (layout false) .none ⟨.natural 0,.notify (.natural 1)⟩
    record later 2 = (.ok 7,14) := by kernel_rfl
example : execute false (layout false) .none ⟨.natural 4,.wait false (.natural 0) (.natural 0)⟩
    record later 2 = (.error .rangeError,3) := by kernel_rfl
example : execute false ⟨false,false,4⟩ .none (call false) record later 2 =
    (.error .typeError,2) := by kernel_rfl
example : execute false (layout true) (.single false) ⟨.natural 0,.wait false .bigZero (.trap .simple)⟩
    record later 2 = (.error .test262Error,6) := by kernel_rfl
example : execute false (layout false) (.single false) ⟨.natural 0,.wait false (.trap .simple) (.natural 0)⟩
    record later 2 = (.error .test262Error,5) := by kernel_rfl
example : ¬ Stops true (layout false) .none (call false) (.raised .typeError) (history false) := by
  intro h
  cases (only_denial false true).mp h


end JsProof.Test262.AtomicPermit.Tests

#print axioms JsProof.Test262.AtomicPermit.permit
#print axioms JsProof.Test262.AtomicPermit.restrict
#print axioms JsProof.Test262.AtomicPermit.replayed
#print axioms JsProof.Test262.AtomicPermit.execute
#print axioms JsProof.Test262.AtomicPermit.sound
#print axioms JsProof.Test262.AtomicPermit.Stops
#print axioms JsProof.Test262.AtomicPermit.stopped_iff
#print axioms JsProof.Test262.AtomicPermit.Stops.unique
#print axioms JsProof.Test262.AtomicPermit.earlier
#print axioms JsProof.Test262.AtomicPermit.denied
#print axioms JsProof.Test262.AtomicPermit.allowed
#print axioms JsProof.Test262.AtomicPermit.forwarded
#print axioms JsProof.Test262.AtomicPermit.async
#print axioms JsProof.Test262.AtomicPermit.notify
#print axioms JsProof.Test262.AtomicPermit.lex
#print axioms JsProof.Test262.AtomicPermit.Program
#print axioms JsProof.Test262.AtomicPermit.layout
#print axioms JsProof.Test262.AtomicPermit.value
#print axioms JsProof.Test262.AtomicPermit.call
#print axioms JsProof.Test262.AtomicPermit.Program.test
#print axioms JsProof.Test262.AtomicPermit.project
#print axioms JsProof.Test262.AtomicPermit.projected
#print axioms JsProof.Test262.AtomicPermit.parse
#print axioms JsProof.Test262.AtomicPermit.Parsed
#print axioms JsProof.Test262.AtomicPermit.parse_iff
#print axioms JsProof.Test262.AtomicPermit.typed
#print axioms JsProof.Test262.AtomicPermit.sizes
#print axioms JsProof.Test262.AtomicPermit.location
#print axioms JsProof.Test262.AtomicPermit.history
#print axioms JsProof.Test262.AtomicPermit.pending
#print axioms JsProof.Test262.AtomicPermit.reached
#print axioms JsProof.Test262.AtomicPermit.denied_wait
#print axioms JsProof.Test262.AtomicPermit.passes_to_host
#print axioms JsProof.Test262.AtomicPermit.only_denial
#print axioms JsProof.Test262.AtomicPermit.recorded
#print axioms JsProof.Test262.AtomicPermit.state_preserved
#print axioms JsProof.Test262.AtomicPermit.frame
#print axioms JsProof.Test262.AtomicPermit.run
#print axioms JsProof.Test262.AtomicPermit.Runs
#print axioms JsProof.Test262.AtomicPermit.Runs.expected
#print axioms JsProof.Test262.AtomicPermit.run_iff
#print axioms JsProof.Test262.AtomicPermit.succeeds
#print axioms JsProof.Test262.AtomicPermit.check
#print axioms JsProof.Test262.AtomicPermit.Effects
#print axioms JsProof.Test262.AtomicPermit.succeeds_iff
#print axioms JsProof.Test262.AtomicPermit.check_iff
#print axioms JsProof.Test262.AtomicPermit.Pass
#print axioms JsProof.Test262.AtomicPermit.pass_both
#print axioms JsProof.Test262.AtomicPermit.pass_sloppy
#print axioms JsProof.Test262.AtomicPermit.pass_strict
#print axioms JsProof.Test262.AtomicPermit.replay
#print axioms JsProof.Test262.AtomicPermit.Pass.disabled_only
