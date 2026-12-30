import ObjectStringSearch

/-! Equal-width indexOf compares all code units. Distinct final
units remain distinct even when their low eight bits coincide. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Strings.Occurrence
open Values (Text Number)

theorem full_width {s q : Text} (width : s.length = q.length) (hit : At s q j) :
    j = 0 ∧ s = q := by
  obtain ⟨bound,actual⟩ := hit
  have zero : j = 0 := by
    rw [width] at bound
    exact Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_right
      (show j + q.length ≤ 0 + q.length by rw [Nat.zero_add];exact bound))
  rw [zero,List.drop_zero,← width,List.take_length] at actual
  exact ⟨zero,actual⟩

theorem different {s q : Text} (width : s.length = q.length) (ne : s ≠ q)
    (position : Number) :
    Search.answer s q position .indexOf = .number (.ofInt (-1)) := by
  have miss : first s q (Search.clamp s position) = none :=
    (first_none (Search.clamp_le _ _)).mpr fun _ _ hit => ne (full_width width hit).2
  rw [Search.answer,miss]
  rfl

theorem high_byte (a b c : Nat) (ne : b ≠ c) (same : b % 256 = c % 256) (position : Number) :
    [a % 256,b % 256] = [a % 256,c % 256] ∧
      Search.answer [a,b] [a,c] position .indexOf = .number (.ofInt (-1)) := by
  refine ⟨by rw [same],different (s := [a,b]) (q := [a,c]) rfl ?_ position⟩
  intro eq
  cases eq
  exact ne rfl

end JsProof.Objects.Strings.Occurrence
