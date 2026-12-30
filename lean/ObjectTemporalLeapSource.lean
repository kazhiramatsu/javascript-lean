import ObjectTemporalLeapKernel

/-!
An invalid zone must give a concrete sub-minute annotation. A missing parser
case cannot witness a range exception. Normal strings carry the ISO derivation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Leap
open Values (Number Text)

inductive Conversion (f : Family) (reject : Bool) : Source → Option ISO.Reading → Prop where
  | text {s v} : ISO.Parsed f s v → Conversion f reject (.text s) (some v)
  | zone {s raw key} : f = .zonedDateTime → ZoneString.parts s = some (raw,some key) →
      ZoneString.seconds key = some () → Conversion f reject (.text s) none
  | range {b} : b.admitted = true → clockFields f = true → reject = true → 60 ≤ b.second →
      Conversion f reject (.fields b) none
  | bag {b x} : b.admitted = true → overflow b f reject = false →
      data b f = some x → x.valid = true → Conversion f reject (.fields b) (some ⟨x,.utc⟩)

variable {f : Family} {reject : Bool} {src : Source} {v : Option ISO.Reading}

theorem converted (hit : convert f reject src = some v) : Conversion f reject src v := by
  cases src with
  | text s =>
    rw [convert] at hit
    split at hit
    next fail =>
      obtain ⟨fam,why⟩ := fail
      cases hit
      unfold invalidZone at why
      cases found : ZoneString.parts s with
      | none => rw [found] at why; cases why
      | some pair =>
        obtain ⟨raw,part⟩ := pair
        cases part with
        | none => rw [found] at why; cases why
        | some key =>
          rw [found] at why
          exact .zone fam found (of_decide_eq_true why)
    next =>
      cases eq : ISO.convert f s <;> rw [eq] at hit
      · cases hit
      cases hit
      exact .text (ISO.parsed eq)
  | fields b =>
    rw [convert,project] at hit
    split at hit
    next ok =>
      split at hit
      next cause =>
        cases hit
        simp only [overflow,Bool.and_eq_true,decide_eq_true_eq] at cause
        exact .range ok cause.1.1 cause.1.2 cause.2
      next no =>
        split at hit
        · cases hit
        next x found =>
          split at hit
          next val =>
            cases hit
            exact .bag ok (Bool.eq_false_iff.mpr no) found val
          next => cases hit
    next => cases hit

theorem Conversion.valid {x} (good : Conversion f reject src (some x)) :
    x.payload.valid = true := by
  cases good with
  | text p => exact p.valid
  | bag _ _ _ ok => exact ok

theorem Conversion.numeric {b} (good : Conversion f reject (.fields b) v) :
    ∀ n ∈ b.parts, (Number.ofInt n).finiteUnits = some (false,n*2^1074) := by
  cases good with
  | range ok _ _ _ | bag ok _ _ _ => exact exact_numbers ok

end JsProof.Objects.Temporal.Leap
