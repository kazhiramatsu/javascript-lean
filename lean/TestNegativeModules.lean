import TestNegativeModuleRead

/-!
Module-goal early errors. The input is the complete, original source string.
The Module goal applies strict restrictions intrinsically. In particular,
an identifier spelled await may be a valid class name in a strict Script
while being forbidden in a Module. No module loader or evaluator is invoked.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.ModuleErrors

abbrev Reason := Observation

/-- The false flag asks Header for raw bytes, never for a strict directive. -/
def inspect (raw : String) : Option Claim := Header.inspect recognize false raw

abbrev Isolated (raw : String) (claim : Claim) := Header.Isolated recognize false raw claim

def Permitted (claim : Claim) : Prop := ∀ q, q ∈ claim.facts → Allowed q

def SyntaxError (raw : String) : Prop := ∃ claim, Isolated raw claim ∧ ¬ Permitted claim

def firstFailure : Facts → Option Reason
  | [] => none
  | q :: qs => if allowed q then firstFailure qs else some q

def check (raw : String) : Option Reason := do
  let claim ← inspect raw
  firstFailure claim.facts

def rejects (raw : String) : Bool := (check raw).isSome

theorem inspect_iff {raw claim} : inspect raw = some claim ↔ Isolated raw claim :=
  Header.inspect_iff

theorem Isolated.scanned {raw claim} (h : Isolated raw claim) :
    ∃ pre body ts, Negative.bytes raw = pre ++ body ∧ Header.source false raw = some body ∧
      Scanned body ts ∧ focus body ts = some claim := by
  obtain ⟨pre, body, encoded, cut, read⟩ := h
  obtain ⟨ts, scan, seen⟩ := recognize_scanned read
  exact ⟨pre, body, ts, encoded, cut, scan, seen⟩

theorem Isolated.indexed {raw summary} (h : Isolated raw (.table summary)) :
    ∃ pre body ts, Negative.bytes raw = pre ++ body ∧ Header.source false raw = some body ∧
      Scanned body ts ∧ Complete ts summary := by
  obtain ⟨pre, body, ts, encoded, cut, scan, seen⟩ := h.scanned
  exact ⟨pre, body, ts, encoded, cut, scan, table_complete seen⟩

theorem Permitted.index {summary} (h : Permitted (.table summary)) : summary.index.Valid := by
  have ok := h (.names summary.index) (List.mem_append_right _ (.head []))
  cases ok with
  | names valid => exact valid

theorem failure {facts reason} (h : firstFailure facts = some reason) :
    reason ∈ facts ∧ ¬ Allowed reason := by
  induction facts with
  | nil => cases h
  | cons q qs ih =>
    unfold firstFailure at h
    cases ok : allowed q with
    | true =>
      rw [ok] at h
      obtain ⟨mem, bad⟩ := ih h
      exact ⟨.tail q mem, bad⟩
    | false =>
      rw [ok] at h
      cases h
      refine ⟨.head _, ?_⟩
      intro yes
      rw [yes.checked] at ok
      cases ok

theorem explains {raw reason} (h : check raw = some reason) :
    ∃ claim, Isolated raw claim ∧ reason ∈ claim.facts ∧ ¬ Allowed reason := by
  unfold check at h
  cases read : inspect raw with
  | none => rw [read] at h; cases h
  | some claim =>
    rw [read] at h
    exact ⟨claim, inspect_iff.mp read, failure h⟩

theorem sound {raw reason} (h : check raw = some reason) : SyntaxError raw := by
  obtain ⟨claim, iso, mem, bad⟩ := explains h
  exact ⟨claim, iso, fun ok => bad (ok reason mem)⟩

theorem rejects_sound {raw} (h : rejects raw = true) : SyntaxError raw := by
  unfold rejects at h
  cases found : check raw with
  | none => rw [found] at h; cases h
  | some _ => exact sound found

theorem SyntaxError.excludes {raw} (bad : SyntaxError raw) (Module : String → Prop)
    (necessary : ∀ s claim, Module s → Isolated s claim → Permitted claim) : ¬ Module raw := by
  obtain ⟨claim, iso, failed⟩ := bad
  exact fun h => failed (necessary raw claim h iso)

theorem control {raw claim} (seen : inspect raw = some claim) (ok : Permitted claim) :
    ¬ SyntaxError raw := by
  have recognized := inspect_iff.mp seen
  rintro ⟨_, isolated, invalid⟩
  cases recognized.unique isolated
  exact invalid ok

end JsProof.Test262.Negative.ModuleErrors
