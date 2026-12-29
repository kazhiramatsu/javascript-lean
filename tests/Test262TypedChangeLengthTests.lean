import Test262TypedChangeLength
import Test262Reflexivity

/-!
Independent controls on line terminators, data descriptors and the
length distinction. The rewrite proof has no bound on the ordinal.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedChangeLength
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

#print axioms JsProof.Test262.TypedChangeLength.repeatedly
#print axioms JsProof.Test262.TypedChangeLength.capture
#print axioms JsProof.Test262.TypedChangeLength.redefine
#print axioms JsProof.Test262.TypedChangeLength.own
#print axioms JsProof.Test262.TypedChangeLength.verified
#print axioms JsProof.Test262.TypedChangeLength.passBoth

theorem missingLine : Read.endCall [⟨.word "var",17,false⟩] = none := rfl

theorem line : Read.endCall [⟨.word "var",17,true⟩] = some [⟨.word "var",17,true⟩] := rfl
theorem restored : Redefined .reverse 1203 3 := redefine _ _ _
theorem synthetic : verify ⟨⟨.literal true [.number (.ofNat 1),.number (.ofNat 3),.number (.ofNat 2)],
    .sort false,[.number (.ofNat 1),.number (.ofNat 2),.number (.ofNat 3)]⟩⟩ = true := by kernel_rfl
theorem rejected : verify ⟨⟨.literal true [],.sort false,[]⟩⟩ = false := by kernel_rfl
#print axioms JsProof.Test262.TypedChangeLength.line
#print axioms JsProof.Test262.TypedChangeLength.restored
#print axioms JsProof.Test262.TypedChangeLength.synthetic
#print axioms JsProof.Test262.TypedChangeLength.rejected

#print axioms JsProof.Test262.TypedChangeLength.missingLine
end JsProof.Test262.TypedChangeLength
