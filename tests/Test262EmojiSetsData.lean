import Test262EmojiSets
import Test262Reflexivity

set_option backward.match.sparseCases false
namespace JsProof.RegExp.Emoji.Examples

-- A member added in 17 can already be a concatenation in 16.
theorem older_segments :
    member .v16 .rgi [0x1F46F,0x1F3FB] = false ∧
    test .v16 .rgi [0x1F46F,0x1F3FB] = true ∧
    member .v17 .modifier [0x1F46F,0x1F3FB] = true := by
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem single_changed :
    test .v16 .rgi [0x1FAEA] = false ∧ test .v17 .rgi [0x1FAEA] = true := by
  exact ⟨by kernel_rfl,by kernel_rfl⟩

theorem stable_flag :
    member .v16 .flag [0x1F1EF,0x1F1F5] = true ∧
    member .v17 .flag [0x1F1EF,0x1F1F5] = true := by
  exact ⟨by kernel_rfl,by kernel_rfl⟩

theorem cap_and_aggregate :
    [0x23,0x2A,0x30,0x31,0x32,0x33,0x34,0x35,0x36,0x37,0x38,0x39].all
      (fun n => member .v16 .keycap [n,0xFE0F,0x20E3] &&
        member .v16 .rgi [n,0xFE0F,0x20E3]) = true := by kernel_rfl

#print axioms JsProof.RegExp.Emoji.Examples.older_segments
#print axioms JsProof.RegExp.Emoji.Examples.single_changed
#print axioms JsProof.RegExp.Emoji.Examples.stable_flag
#print axioms JsProof.RegExp.Emoji.Examples.cap_and_aggregate

end JsProof.RegExp.Emoji.Examples
