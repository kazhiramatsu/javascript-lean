import FlowClassStringReplaceFile

/-! Counterexample to identifying the checker guard with the semantic
    result bound. The single empty match, replaced by $&, leaves a
    string of 21846 units unchanged. The estimate is 65538. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.StringReplace.ReplaceFlow
open Objects
open Objects.Strings.Replacement
open Values (Text Datum)
open Flow.Linear (Code effect sequence machine fetch insist Confirms expectTrue)
open Flow.Linear.Query (Reads)
open Flow.TextReplacement (findAll indices fill filled)
variable {W : Type}

theorem budget_limit {s : Text} (size : s.length = 21846) (valid : Text.Valid s) (h : W) :
    Flow.Runs machine (emit false .once s [] [36,38]) h s h ∧
    ¬ ∃ u t, Flow.Runs machine (emit true .once s [] [36,38]) h u t := by
  have same := identity .once s []
  have first : Strings.Occurrence.first s [] 0 = some 0 :=
    first_iff.mpr ⟨Nat.le_refl _,Strings.Occurrence.empty.mpr (Nat.zero_le _),
      fun j _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  have is : positions .once s [] = [0] := by rw [positions,scan,first]
  constructor
  · rw [← Flow.VM.execution_iff,(emit_effect ..).trace,emitted_iff,← apply_iff]
    exact ⟨⟨same,valid,by rw [size]; decide⟩,rfl⟩
  rintro ⟨u,t,run⟩
  have bad : build .once s [] [36,38] = some u :=
    ((emit_effect ..).trace.mp (Flow.VM.execution_iff.mpr run)).1
  have bound : ¬ s.length + [0].length * [36,38].length * max 1 s.length ≤ 65536 := by
    rw [size]; decide
  unfold build at bad
  dsimp only at bad
  rw [is,ite_eq_right bound] at bad
  cases bad

theorem counterexample (h : W) :
    ∃ s : Text, Flow.Runs machine (emit false .once s [] [36,38]) h s h ∧
      ¬ ∃ u t, Flow.Runs machine (emit true .once s [] [36,38]) h u t := by
  have letters (n : Nat) : Text.Valid (List.replicate n 65) := by
    induction n with
    | zero => intro x seen; cases seen
    | succ n ih =>
      intro x seen
      rw [List.replicate_succ] at seen
      cases seen with
      | head => decide
      | tail _ rest => exact ih x rest
  exact ⟨_,budget_limit List.length_replicate (letters 21846) h⟩

end JsProof.Test262.StringReplace.ReplaceFlow
