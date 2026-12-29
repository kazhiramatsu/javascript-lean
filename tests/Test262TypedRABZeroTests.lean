import Test262Reflexivity
import Test262TypedRABZero

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedRABZero.Checks
open Objects Values


def synthetic : TypedRABZero.Program := ⟨3,⟨7,0⟩,⟨2,0⟩⟩

example : verify synthetic = true := by kernel_rfl
example : verify {synthetic with cross:=⟨1,1⟩} = false := by kernel_rfl
example : verify {synthetic with n:=11} = false := by kernel_rfl
example : (grouped [.size 3,.setup false,.loop ⟨1,0⟩,.check false]).isSome = false :=
  by kernel_rfl
example : (read "var N=3;").isSome = true := by kernel_rfl
example : (read "var N=3;side();").isSome = false := by kernel_rfl
example : (lexAll pair).toOption.isSome = true := by kernel_rfl
example : (lexAll "`${SourceTA.name} to ${evil()}`").toOption.isSome = false :=
  by kernel_rfl
example : (read "for(var startIndex=0; startIndex<=N; ++startIndex){buffer.resize(byteLength);ta.fill(7);var start={valueOf(){ta.buffer.resize(0);return startIndex;}};var sliced=ta.slice(start);").isSome = true := by kernel_rfl
example : (read "for(var startIndex=0; startIndex<=N; ++startIndex){buffer.resize(byteLength);ta.fill(7);var start={valueOf(){ta.buffer.resize(0);return\nstartIndex;}};var sliced=ta.slice(start);").isSome = false := by kernel_rfl

example : moved .int8 .float64 3 1 =
    .copy (TypedSpeciesDefault.fresh .float64 2) (source .int8 0) 1 0 := rfl
example : moved .int8 .float64 3 3 =
    .empty (TypedSpeciesDefault.fresh .float64 0) := rfl
example : which true .int8 .int8 = .identical := rfl
example : which true .int8 .uint8 = .distinct := rfl
example : which false .int8 .int8 = .inherited := rfl

#print axioms JsProof.Test262.TypedRABZero.Staged.passBoth
#print axioms JsProof.Test262.TypedRABZero.trace
#print axioms JsProof.Test262.TypedRABZero.invoked
#print axioms JsProof.Test262.TypedRABZero.Choice.applied
#print axioms JsProof.Test262.TypedRABZero.idle
end JsProof.Test262.TypedRABZero.Checks
