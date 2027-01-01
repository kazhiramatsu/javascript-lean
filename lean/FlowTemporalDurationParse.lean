import ObjectTemporalDurationParse

/-!
The seven-column parsing budget is complete. Every field consumes a strictly
later column, including after the transition from the date to the time part.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalDurationParse
open Objects.Temporal.DurationLiteral
open Objects.Temporal (Duration)
open Values (Text)
variable {prev fuel : Nat} {neg : Bool} {s t : Text}
  {k : Column} {f : Field} {d e : Duration}

private theorem next {A B : Type} {x : Option A} {g : A → Option B} {y : B}
    (eq : x.bind g = some y) : ∃ a, x = some a ∧ g a = some y := by
  cases x with
  | none => cases eq
  | some a => exact ⟨a,rfl,eq⟩

theorem increasing (hit : read prev s = some (k,f,t)) :
    prev < k.order ∧ k.order ≤ 7 := by
  unfold Objects.Temporal.DurationLiteral.read at hit
  obtain ⟨⟨_,_,_⟩,_,rest⟩ := next hit
  obtain ⟨key,_,rest⟩ := next rest
  obtain ⟨_,passed,rest⟩ := next rest
  have lt : prev < key.order := by
    rw [guard] at passed
    split at passed
    · assumption
    · cases passed
  have le : key.order ≤ 7 := by cases key <;> decide
  dsimp only at rest
  split at rest
  · obtain ⟨_,_,rest⟩ := next rest
    cases rest
    exact ⟨lt,le⟩
  · cases rest
    exact ⟨lt,le⟩

theorem components_complete (proof : Components neg prev d s e)
    (enough : 7 ≤ prev + fuel) : parts neg fuel prev d s = some e := by
  induction proof generalizing fuel with
  | @last p d s k f ok =>
    cases fuel with
    | zero => exact False.elim ((Nat.not_lt.mpr enough)
        (Nat.lt_of_lt_of_le (increasing ok).1 (increasing ok).2))
    | succ => rw [parts,ok];rfl
  | @step p d s k f c t out ok _ ih =>
    cases fuel with
    | zero => exact False.elim ((Nat.not_lt.mpr enough)
        (Nat.lt_of_lt_of_le (increasing ok).1 (increasing ok).2))
    | succ n =>
      have bound := Nat.add_le_add_right (increasing ok).1 n
      rw [Nat.succ_add] at bound
      rw [parts,ok]
      exact ih (Nat.le_trans enough bound)

theorem parse_iff : parse s = some d ↔ Parsed s d := by
  refine ⟨parsed,?_⟩
  rintro ⟨neg,tail,sign,components⟩
  rw [parse,sign]
  exact components_complete components (by decide : 7 ≤ 0 + 7)

end JsProof.Test262.TemporalDurationParse
