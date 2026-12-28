import ObjectRegExpRenderingChoice

/-! Standards boundary examples. Each input is a small spelling
witness. These are not replays of original scripts. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.RegExpRenderingChoice
open Values (Text)
open RegExpDisplay (Original)
open RegExpQuotation (Same admitted)

theorem witness (s units : Text)
    (left : (Strings.allowed s && Strings.allowed (unchanged.program ⟨s,[]⟩)) = true)
    (right : (Strings.allowed (escaped.render ⟨s,[]⟩) &&
      Strings.allowed (escaped.program ⟨s,[]⟩)) = true)
    (raw : parse (unchanged.program ⟨s,[]⟩) = some (machine units))
    (alternative : parse (escaped.program ⟨s,[]⟩) = some (machine units))
    (different : escaped.render ⟨s,[]⟩ ≠ s) :
    Ambiguous s :=
  ambiguous ⟨s,[]⟩ (admitted _ _ _ (Same.refl _) left raw)
    (admitted _ _ _ (Same.refl _) right alternative) different rfl

theorem single_digit : Ambiguous [49] :=
  witness _ [49] rfl rfl rfl rfl (by decide)

theorem single_punctuation : Ambiguous [59] :=
  witness _ [59] rfl rfl rfl rfl (by decide)

theorem escaped_punctuation : Ambiguous [92,59] :=
  witness _ [59] rfl rfl rfl rfl (by decide)

theorem pair_digit : Ambiguous [49,97] :=
  witness _ [49,97] rfl rfl rfl rfl (by decide)

theorem prefixed_punctuation : Ambiguous [110,110,110,110,59] :=
  witness _ [110,110,110,110,59] rfl rfl rfl rfl (by decide)

theorem comma_punctuation : Ambiguous [44,92,59] :=
  witness _ [44,59] rfl rfl rfl rfl (by decide)

theorem letter_punctuation : Ambiguous [97,92,59] :=
  witness _ [97,59] rfl rfl rfl rfl (by decide)

theorem vowel_separator : Ambiguous [6158] :=
  witness _ [6158] rfl rfl rfl rfl (by decide)

end JsProof.Objects.RegExpRenderingChoice

open JsProof.Objects.RegExpRenderingChoice
#print axioms JsProof.Objects.RegExpRenderingChoice.roundtrip
#print axioms JsProof.Objects.RegExpRenderingChoice.parses
#print axioms JsProof.Objects.RegExpRenderingChoice.ambiguous
#print axioms JsProof.Objects.RegExpRenderingChoice.witness
#print axioms JsProof.Objects.RegExpRenderingChoice.single_digit
#print axioms JsProof.Objects.RegExpRenderingChoice.single_punctuation
#print axioms JsProof.Objects.RegExpRenderingChoice.escaped_punctuation
#print axioms JsProof.Objects.RegExpRenderingChoice.pair_digit
#print axioms JsProof.Objects.RegExpRenderingChoice.prefixed_punctuation
#print axioms JsProof.Objects.RegExpRenderingChoice.comma_punctuation
#print axioms JsProof.Objects.RegExpRenderingChoice.letter_punctuation
#print axioms JsProof.Objects.RegExpRenderingChoice.vowel_separator
