import TestNegativeRawRead

set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.RawErrors

abbrev Reason := Claim

def check (raw : String) : Option Reason := do
  let q ← inspect raw
  if permitted q then none else some q

def rejects (raw : String) : Bool := (check raw).isSome

def SyntaxError (raw : String) : Prop :=
  ∃ claim, Isolated raw claim ∧ ¬ Permitted claim

theorem explains {raw q} (h : check raw = some q) :
    Isolated raw q ∧ ¬ Permitted q := by
  unfold check at h
  cases read : inspect raw with
  | none => rw [read] at h; cases h
  | some claim =>
    rw [read] at h
    change (if permitted claim then none else some claim) = some q at h
    cases good : permitted claim with
    | true => rw [good] at h; cases h
    | false =>
      rw [good] at h
      cases h
      refine ⟨inspect_iff.mp read, ?_⟩
      intro valid
      rw [accepted valid] at good
      cases good

theorem sound {raw reason} (h : check raw = some reason) : SyntaxError raw :=
  ⟨_, explains h⟩

theorem rejects_sound {raw} (h : rejects raw = true) : SyntaxError raw := by
  unfold rejects at h
  cases result : check raw with
  | none => rw [result] at h; cases h
  | some _ => exact sound result

theorem control {raw q} (read : inspect raw = some q) (valid : Permitted q) :
    ¬ SyntaxError raw := by
  rintro ⟨_, iso, bad⟩
  cases (inspect_iff.mp read).unique iso
  exact bad valid

theorem SyntaxError.excludes {raw} (bad : SyntaxError raw)
    (Script : String → Prop)
    (necessary : ∀ s q, Script s → Isolated s q → Permitted q) : ¬ Script raw := by
  obtain ⟨claim, iso, bad⟩ := bad
  intro valid
  exact bad (necessary raw claim valid iso)

end JsProof.Test262.Negative.RawErrors
