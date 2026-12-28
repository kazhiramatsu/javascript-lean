import ObjectTemporalCalendarId
import ObjectTemporalStrings

/-!
A successful annotation scan yields an independent derivation. The
converse to walks needs an invariant because a Calendar cannot have
been recorded before an annotation was seen.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Objects.Temporal
open Values (Text)
namespace ISO

def Coherent (s : State) := s.started = false → s.calendar = none

theorem continuing {s n t} (inv : Coherent s) (ok : step s n = .ok t) :
    Continues s n t ∧ Coherent t := by
  obtain ⟨b,c⟩ := s
  cases n with
  | zone =>
    cases b with
    | true => cases ok
    | false =>
      have empty : c = none := inv rfl
      subst c
      cases ok
      exact ⟨.zone,fun _ => rfl⟩
  | tagged flag k =>
    rw [step] at ok
    split at ok
    · cases ok
    next good =>
      split at ok
      next key =>
        subst k
        cases c with
        | none =>
          cases ok
          exact ⟨.first _ _,fun h => by cases h⟩
        | some prev =>
          cases b with
          | false => cases inv rfl
          | true =>
            cases flag <;> cases prev <;> cases ok
            exact ⟨.repeated,fun h => by cases h⟩
      next other =>
        cases flag with
        | true => cases ok
        | false =>
          cases ok
          have valid : keyOK k = true := by
            cases hit : keyOK k with
            | true => rfl
            | false => exact False.elim (good (by rw [hit];rfl))
          exact ⟨.ignored _ valid other,fun h => by cases h⟩

theorem accepted {s ns t} (inv : Coherent s) (ok : walk s ns = .ok t) :
    Accepted s ns t := by
  induction ns generalizing s with
  | nil => cases ok; exact .done _
  | cons a xs ih =>
    rw [walk] at ok
    split at ok
    next m hit =>
      obtain ⟨advance,coherent⟩ := continuing inv hit
      exact .more advance (ih coherent ok)
    · cases ok

theorem inspected {s t} (ok : inspect s = .ok t) :
    ∃ ns, Possible s ns t := by
  unfold inspect at ok
  split at ok
  · cases ok
  next minus =>
    split at ok
    · cases ok
    next year =>
      split at ok
      · cases ok
      next precision =>
        split at ok
        · cases ok
        next ns hit =>
          exact ⟨ns,⟨Bool.eq_false_iff.mpr minus,Bool.eq_false_iff.mpr year,
            Bool.eq_false_iff.mpr precision,hit,accepted (fun _ => rfl) ok⟩⟩

theorem common {g s t} (ok : inspectFor g s = .ok t) : inspect s = .ok t := by
  unfold inspectFor at ok
  split at ok <;> try cases ok
  split at ok <;> try cases ok
  split at ok <;> first | exact ok | cases ok

end ISO

end JsProof.Objects.Temporal
