import Test262AtomicPause
import Test262Reflexivity

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

namespace JsProof.Test262.AtomicPause.Tests


def test (p : Profile) (s : String) : Bool :=
  match lex s with
  | .error _ => false
  | .ok ts => match parse ts with
    | none => false
    | some ast => checkAs p ast

def call (args : String) :=
  "assert.sameValue(Atomics.pause(" ++ args ++ "),undefined,'stops');"

def construct (method : String) (sep := " ") (error := "TypeError") :=
  "assert.sameValue(isConstructor(Atomics.pause),false,'closed');" ++
  "assert.throws(" ++ error ++ ",()" ++ sep ++ "=>{new Atomics." ++ method ++ "();});"

example : test .call (call "") = true := by kernel_rfl
example : test .call (call "0") = false := by kernel_rfl
example : test .call (call "get()") = false := by kernel_rfl
example : test .call (call "" ++ "later();") = false := by kernel_rfl
example : test .constructor (call "") = false := by kernel_rfl
example : test .constructor (construct "pause") = true := by kernel_rfl
example : test .constructor (construct "wait") = false := by kernel_rfl
example : test .constructor (construct "pause" "\n") = false := by kernel_rfl
example : test .constructor (construct "pause" " " "RangeError") = false := by kernel_rfl
example : test .constructor (construct "pause" ++ call "") = false := by kernel_rfl
example : test .call (construct "pause") = false := by kernel_rfl
example : signalAfter (some Nat.succ) 7 2 = 9 := by kernel_rfl
example : signalAfter none 7 2 = 2 := by kernel_rfl


end JsProof.Test262.AtomicPause.Tests

#print axioms JsProof.Test262.AtomicPause.entry
#print axioms JsProof.Test262.AtomicPause.memberPath
#print axioms JsProof.Test262.AtomicPause.library
#print axioms JsProof.Test262.AtomicPause.bound
#print axioms JsProof.Test262.AtomicPause.callable_only
#print axioms JsProof.Test262.AtomicPause.attempt
#print axioms JsProof.Test262.AtomicPause.rejected
#print axioms JsProof.Test262.AtomicPause.statements
#print axioms JsProof.Test262.AtomicPause.completes
#print axioms JsProof.Test262.AtomicPause.World
#print axioms JsProof.Test262.AtomicPause.invoke
#print axioms JsProof.Test262.AtomicPause.Paused
#print axioms JsProof.Test262.AtomicPause.invoke_iff
#print axioms JsProof.Test262.AtomicPause.Paused.unchanged
#print axioms JsProof.Test262.AtomicPause.Paused.unique
#print axioms JsProof.Test262.AtomicPause.Repeated
#print axioms JsProof.Test262.AtomicPause.signalAfter
#print axioms JsProof.Test262.AtomicPause.repeated_iff
#print axioms JsProof.Test262.AtomicPause.lex
#print axioms JsProof.Test262.AtomicPause.Profile
#print axioms JsProof.Test262.AtomicPause.Program
#print axioms JsProof.Test262.AtomicPause.pause
#print axioms JsProof.Test262.AtomicPause.readProgram
#print axioms JsProof.Test262.AtomicPause.parse
#print axioms JsProof.Test262.AtomicPause.consumed
#print axioms JsProof.Test262.AtomicPause.run
#print axioms JsProof.Test262.AtomicPause.Runs
#print axioms JsProof.Test262.AtomicPause.run_iff
#print axioms JsProof.Test262.AtomicPause.succeeds
#print axioms JsProof.Test262.AtomicPause.check
#print axioms JsProof.Test262.AtomicPause.Effects
#print axioms JsProof.Test262.AtomicPause.succeeds_iff
#print axioms JsProof.Test262.AtomicPause.check_iff
#print axioms JsProof.Test262.AtomicPause.Pass
#print axioms JsProof.Test262.AtomicPause.pass_both
#print axioms JsProof.Test262.AtomicPause.pass_sloppy
#print axioms JsProof.Test262.AtomicPause.pass_strict
#print axioms JsProof.Test262.AtomicPause.replay
#print axioms JsProof.Test262.AtomicPause.checkAs
#print axioms JsProof.Test262.AtomicPause.PassAs
#print axioms JsProof.Test262.AtomicPause.pass_as
#print axioms JsProof.Test262.AtomicPause.PassAs.observes
