import ObjectTemporalTimeDesignatorGrammar

/-!
For supported strings, every result carries evidence of its precise
grammar branch. In particular a complete date cannot be converted to
midnight by omitting the time.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.TimeDesignator
open Values (Number Text)

def classify (s : Text) : Option Verdict :=
  match ISO.date s with
  | some (_,[]) => some (.bad .dateOnly)
  | _ =>
    match s with
    | 32::_ => some (.bad .space)
    | _ =>
      if tailOK (tail s) then
        match wall (core s) with
        | none => none
        | some t => if conflict (core s) then some (.bad .overlap) else some (.ok t)
      else none

theorem classified {s : Text} {v : Verdict} (h : classify s = some v) : Derivation s v := by
  unfold classify at h
  split at h
  · next d eq => cases h; exact .needsTime eq
  · split at h
    · cases h; exact .separator rfl
    · split at h
      · next tail =>
        split at h
        · cases h
        · next t hit =>
          split at h
          · next overlap =>
            cases h
            have why := denied overlap
            exact .denied tail (clock hit) why.1 why.2
          · next ok =>
            cases h
            exact .accepted tail (clock hit) (unique (Bool.eq_false_iff.mpr ok))
      · cases h

theorem valid {s : Text} {t : Time} (h : classify s = some (.ok t)) :
    t.valid = true := by
  cases classified h with
  | accepted _ read _ => exact read.valid

theorem date_only {s d} (eq : ISO.date s = some (d,[])) :
    classify s = some (.bad .dateOnly) := by
  unfold classify
  rw [eq]

theorem no_time {s d t} (eq : ISO.date s = some (d,[])) : classify s ≠ some (.ok t) := by
  rw [date_only eq]
  intro h
  cases h

theorem no_overlap {s t} (read : classify s = some (.ok t)) (bare : marked (core s) = false) :
    asMonthDay (core s) = none ∧ asYearMonth (core s) = none := by
  cases classified read with
  | accepted _ _ safe =>
    rcases safe with h|h
    · rw [bare] at h
      contradiction
    · exact h

end JsProof.Objects.Temporal.TimeDesignator
