import TestNegativeUnicodeRead

set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.UnicodeSets

def inspect (strict : Bool) (text : String) : Option Claim :=
  Header.inspect recognize strict text

def check (strict : Bool) (text : String) : Option Reason := do
  let claim ← inspect strict text
  if permitted strict claim then none else some (reason claim)

def rejects (strict : Bool) (text : String) : Bool := (check strict text).isSome

abbrev Isolated := Header.Isolated recognize

def SyntaxError (strict : Bool) (text : String) : Prop :=
  ∃ claim, Isolated strict text claim ∧ ¬ Permitted strict claim

theorem inspect_iff {strict text claim} :
    inspect strict text = some claim ↔ Isolated strict text claim := Header.inspect_iff

theorem explains {strict text why} (h : check strict text = some why) :
    ∃ claim, Isolated strict text claim ∧ permitted strict claim = false ∧ reason claim = why := by
  unfold check at h
  cases seen : inspect strict text with
  | none => rw [seen] at h; cases h
  | some claim =>
    rw [seen] at h
    change (if permitted strict claim then none else some (reason claim)) = some why at h
    cases ok : permitted strict claim with
    | true => rw [ok] at h; cases h
    | false =>
      rw [ok] at h
      cases h
      exact ⟨claim, inspect_iff.mp seen, ok, rfl⟩

theorem sound {strict text reason} (h : check strict text = some reason) :
    SyntaxError strict text := by
  obtain ⟨claim, iso, bad, _⟩ := explains h
  refine ⟨claim, iso, ?_⟩
  intro allowed
  rw [allowed.checked] at bad
  cases bad

theorem rejects_sound {strict text} (h : rejects strict text = true) :
    SyntaxError strict text := by
  unfold rejects at h
  cases found : check strict text with
  | none => rw [found] at h; cases h
  | some _ => exact sound found

theorem SyntaxError.excludes {strict text} (bad : SyntaxError strict text)
    (Script : Bool → String → Prop)
    (necessary : ∀ s t c, Script s t → Isolated s t c → Permitted s c) :
    ¬ Script strict text := by
  obtain ⟨claim, iso, bad⟩ := bad
  intro script
  exact bad (necessary strict text claim script iso)

theorem control {strict text claim} (seen : inspect strict text = some claim)
    (ok : Permitted strict claim) : ¬ SyntaxError strict text := by
  have recognized := inspect_iff.mp seen
  rintro ⟨_, isolated, invalid⟩
  cases recognized.unique isolated
  exact invalid ok

theorem SyntaxError.strict {text} (raw : SyntaxError false text) : SyntaxError true text := by
  obtain ⟨claim, iso, bad⟩ := raw
  exact ⟨claim, iso.strict, fun h => bad h.sloppy⟩

theorem both {text reason} (h : check false text = some reason) :
    SyntaxError false text ∧ SyntaxError true text := by
  have raw := sound h
  exact ⟨raw, raw.strict⟩

theorem rejects_both {text} (h : rejects false text = true) :
    SyntaxError false text ∧ SyntaxError true text := by
  have raw := rejects_sound h
  exact ⟨raw, raw.strict⟩


theorem Isolated.pattern {strict text claim} (h : Isolated strict text claim) :
    ∃ pre body raw flags, bytes (effective strict text) = pre ++ body ∧
      unicodeLiteral body = some (raw, flags) ∧
      observe (flags.any (fun c => decide (c = 'v'))) raw = some claim := by
  obtain ⟨pre, body, raw, _, ok⟩ := h
  obtain ⟨pattern, flags, literal, seen⟩ := recognize_sound ok
  exact ⟨pre, body, pattern, flags, raw, literal, seen⟩

end JsProof.Test262.Negative.UnicodeSets
