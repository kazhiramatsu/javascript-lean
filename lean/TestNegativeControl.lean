import TestNegativeControlBasics

set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.ControlErrors

structure Claim where
  facts : Facts
  deriving Repr

def facts (ts : Tokens) : Facts :=
  (flow 24 [] ts).getD [] ++ shapes ts ++ scopeFacts ts ++ basicFacts ts

def recognize (body : List Char) : Option Claim := do
  let ts ← scan 160 body
  guard (!(facts ts).isEmpty)
  return ⟨facts ts⟩

abbrev Reason := Observation

def inspect (strict : Bool) (text : String) : Option Claim :=
  Header.inspect recognize strict text

def firstFailure (strict : Bool) : Facts → Option Reason
  | [] => none
  | q :: qs => if allowed strict q then firstFailure strict qs else some q

def check (strict : Bool) (text : String) : Option Reason := do
  let claim ← inspect strict text
  firstFailure strict claim.facts

def rejects (strict : Bool) (text : String) : Bool := (check strict text).isSome

abbrev Isolated := Header.Isolated recognize

def Permitted (strict : Bool) (claim : Claim) : Prop :=
  ∀ q, q ∈ claim.facts → Allowed strict q

def SyntaxError (strict : Bool) (text : String) : Prop :=
  ∃ claim, Isolated strict text claim ∧ ¬ Permitted strict claim

theorem inspect_iff {strict text claim} :
    inspect strict text = some claim ↔ Isolated strict text claim := Header.inspect_iff

theorem Isolated.scanned {strict text claim} (h : Isolated strict text claim) :
    ∃ pre body ts, bytes (effective strict text) = pre ++ body ∧
      Scanned body ts ∧ facts ts = claim.facts := by
  obtain ⟨pre, body, bytesEq, _, ok⟩ := h
  unfold recognize at ok
  cases seen : scan 160 body with
  | none => rw [seen] at ok; cases ok
  | some ts =>
    rw [seen] at ok
    change (do guard (!(facts ts).isEmpty); return Claim.mk (facts ts)) = some claim at ok
    cases empty : (facts ts).isEmpty with
    | true => rw [empty] at ok; cases ok
    | false =>
      rw [empty] at ok
      cases ok
      exact ⟨pre, body, ts, bytesEq, scan_sound seen, rfl⟩

theorem Permitted.sloppy {claim} (h : Permitted true claim) : Permitted false claim :=
  fun q found => (h q found).sloppy

theorem failure {strict facts reason} (h : firstFailure strict facts = some reason) :
    reason ∈ facts ∧ ¬ Allowed strict reason := by
  induction facts with
  | nil => cases h
  | cons q qs ih =>
    unfold firstFailure at h
    cases ok : allowed strict q with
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

theorem explains {strict text why} (h : check strict text = some why) :
    ∃ claim, Isolated strict text claim ∧ why ∈ claim.facts ∧ ¬ Allowed strict why := by
  unfold check at h
  cases seen : inspect strict text with
  | none => rw [seen] at h; cases h
  | some claim =>
    rw [seen] at h
    exact ⟨claim, inspect_iff.mp seen, failure h⟩

theorem sound {strict text reason} (h : check strict text = some reason) :
    SyntaxError strict text := by
  obtain ⟨claim, iso, mem, bad⟩ := explains h
  exact ⟨claim, iso, fun ok => bad (ok reason mem)⟩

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


end JsProof.Test262.Negative.ControlErrors
