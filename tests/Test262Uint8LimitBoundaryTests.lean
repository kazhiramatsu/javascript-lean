import ObjectUint8DecodePrefix

/-! API-level contrast for the same four sextets and an arbitrary suffix. -/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Objects.Uint8Text.Base64.Boundary
open JsProof.Values (Text)

theorem block : Whole [0x69,0xa6,0x9a] :=
  .step (by decide) (by decide) (by decide) .nil

theorem full (mode : Tail) (s : Text) :
    decode false mode (97::97::97::97::s) 3 = ⟨4,[0x69,0xa6,0x9a],false⟩ :=
  block.at_limit s

theorem spare (mode : Tail) (s : Text) :
    decode false mode (97::97::97::97::35::s) 4 = ⟨4,[0x69,0xa6,0x9a],true⟩ := by
  have failed : decode false mode (35::s) 1 = halt true := by rfl
  exact block.bad_suffix failed

end JsProof.Objects.Uint8Text.Base64.Boundary

#print axioms JsProof.Objects.Uint8Text.Base64.Boundary.block
#print axioms JsProof.Objects.Uint8Text.Base64.Boundary.full
#print axioms JsProof.Objects.Uint8Text.Base64.Boundary.spare
