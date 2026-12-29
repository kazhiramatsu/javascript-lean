import Test262Reflexivity
import Test262TypedSubDetach

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedSubDetach.Checks
open Objects Values



def exampleProgram : TypedSubDetach.Program := ⟨0,1,1,1⟩

example : verify exampleProgram = true := by kernel_rfl
example : Passed exampleProgram := verified rfl
example : verify ⟨3,7,2,0⟩ = true := by kernel_rfl
example : verify ⟨0,1,1,0⟩ = false := by kernel_rfl
example : verify ⟨1,0,1,0⟩ = false := by kernel_rfl
example : verify ⟨129,0,2,0⟩ = false := by kernel_rfl
example : arguments exampleProgram .int32 = .region TypedSpecies.sourceBuffer 4 (some 1) := rfl
example : (current .int32 (detach initial)).byteOffset = 0 := rfl
example : (current .int32 (detach initial)).view.offset = 4 := rfl

def accepts (s : String) :=
  match lexAll s with
  | .ok ts => (Read.detach ts).isSome
  | .error _ => false

example : accepts "var end={valueOf(){$DETACHBUFFER(ab);return 7;}};" = true := by kernel_rfl
example : accepts "var end={valueOf(){$DETACHBUFFER(ta);return 7;}};" = false := by kernel_rfl
example : accepts "var end={valueOf(){$DETACHBUFFER(ab);return/*\n*/7;}};" = false := by kernel_rfl

example : ¬ TypedArrays.Species.Produced (engine ⟨1,0,1,0⟩ .int8) (sample .int8)
    (arguments ⟨1,0,1,0⟩ .int8) (detach initial)
    (.normal (TypedSpeciesDefault.fresh .int8 0),final ⟨1,0,1,0⟩ .int8) :=
  refused (p:=⟨1,0,1,0⟩) (e:=.int8) (by decide)

#print axioms JsProof.Test262.TypedSubDetach.passBoth
#print axioms JsProof.Test262.TypedSubDetach.prepared
#print axioms JsProof.Test262.TypedSubDetach.created
#print axioms JsProof.Test262.TypedSubDetach.refused

end JsProof.Test262.TypedSubDetach.Checks
