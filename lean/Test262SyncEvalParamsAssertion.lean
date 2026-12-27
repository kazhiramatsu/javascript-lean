import Test262SyncEvalParamsNormal

/-!
Success is equivalent to all source assertions on the two lookups and the single increment. An attempted read with no binding cannot pass.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.SyncEvalParams
def Accepted (r : Option Receipt) : Prop := ∃ row, r = some row ∧ row.Accepted

theorem accepted_iff (row : Receipt) : Accepted (some row) ↔ row.Accepted := by
  constructor
  · rintro ⟨_,e,h⟩; cases e; exact h
  · exact fun h => ⟨row,rfl,h⟩

theorem Block.attempt_iff (b : Block) (raw : Cell) (saved : Option Cell) :
    Accepted (b.attempt raw saved) ↔ b.Expected raw saved := by
  unfold attempt Expected
  dsimp only
  by_cases first : raw.view b.typeOf ≠ .text b.expected
  · rw [ite_eq_left first]
    constructor
    · rintro ⟨row,eq,h⟩
      cases eq; cases h
    · exact fun h => False.elim (first h.1)
  · have good := Decidable.of_not_not first
    rw [ite_eq_right first]
    cases goal : b.saved with
    | none =>
      change Accepted (some (afterCount _ none _)) ↔ _
      rw [accepted_iff,advanced]
      exact ⟨fun h => ⟨good,(fun _ q => by cases q),h⟩,fun h => h.2.2⟩
    | some text =>
      cases saved with
      | none =>
        constructor
        · rintro ⟨_,bad,_⟩; cases bad
        · intro ok; cases ok.2.1 text rfl
      | some answer =>
        change Accepted (if answer ≠ .text text then
          some ⟨_,some answer,0,.closure⟩ else some (afterCount _ (some answer) _)) ↔ _
        by_cases fail : answer ≠ .text text
        · rw [ite_eq_left fail,accepted_iff]
          constructor
          · intro bad; cases bad
          · exact fun h => False.elim (fail (Option.some.inj (h.2.1 text rfl)))
        · rw [ite_eq_right fail,accepted_iff,advanced]
          constructor
          · intro count
            refine ⟨good,?_,count⟩
            intro expected same
            cases same
            exact congrArg some (Decidable.of_not_not fail)
          · exact fun h => h.2.2

theorem Block.count_iff (b : Block) (v : Cell) (save : Bool) :
    Accepted (b.count v save) ↔
      b.Expected (b.binding.shadows v) (if save then some v else none) :=
  b.attempt_iff ..

end JsProof.Test262.SyncEvalParams
