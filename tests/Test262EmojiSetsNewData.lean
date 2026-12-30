import Test262EmojiSets
import Test262Reflexivity

/-! Concrete witnesses for the change of property languages. The claim
is about these inputs and these flags, independent of any engine. -/
set_option backward.match.sparseCases false
namespace JsProof.RegExp.Emoji.Version17

def introduced (p : Category) (xs : List Nat) : Bool :=
  !test .v16 p xs && test .v17 p xs

theorem distinct {p xs} (ok : introduced p xs = true) :
    ¬ Matches .v16 p xs ∧ Matches .v17 p xs := by
  obtain ⟨before,after⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨?_,test_iff.mp after⟩
  intro yes
  rw [test_iff.mpr yes] at before
  cases before

theorem road : introduced .basic [0x1F6D8] = true := by kernel_rfl

theorem gesture : introduced .modifier [0x1F46F,0x1F3FD] = true := by kernel_rfl

theorem pair :
    introduced .zwj [0x1F468,0x1F3FB,0x200D,0x1F430,0x200D,0x1F468,0x1F3FC] = true :=
  by kernel_rfl

theorem aggregated : introduced .rgi [0x1FAEA] = true := by kernel_rfl

theorem prefixed : introduced .rgi [0x1F600,0x1FAEA] = true := by kernel_rfl

theorem unchanged : introduced .rgi [0x1F46F,0x1F3FD] = false := by kernel_rfl

#print axioms JsProof.RegExp.Emoji.Version17.distinct
#print axioms JsProof.RegExp.Emoji.Version17.road
#print axioms JsProof.RegExp.Emoji.Version17.gesture
#print axioms JsProof.RegExp.Emoji.Version17.pair
#print axioms JsProof.RegExp.Emoji.Version17.aggregated
#print axioms JsProof.RegExp.Emoji.Version17.prefixed
#print axioms JsProof.RegExp.Emoji.Version17.unchanged

end JsProof.RegExp.Emoji.Version17
