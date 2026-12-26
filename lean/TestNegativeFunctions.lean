import TestNegativeFunctionEdges

/-!
Anchored Script checks for callable forms, their lexical scope,
object literal and update contexts. The local token stream is never
restarted at a later arbitrary position in the input.
-/
set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.FunctionErrors

def statement (raw : List Char) (ts : Bindings.Tokens) : Option Facts := do
  let facts := syntaxFacts raw ++ targetFacts raw ++ boundaries raw ++ functionFacts ts
  guard (!facts.isEmpty)
  return facts

structure Claim where
  facts : Facts
  suffix : List Char
  deriving Repr

def recognize (cs : List Char) : Option Claim := do
  let (ts, last) := IterationErrors.window 6 cs
  let facts ← statement cs ts
  return ⟨facts, last.rest⟩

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

theorem unread {body claim} (h : recognize body = some claim) :
    Suffix body claim.suffix := by
  unfold recognize at h
  cases read : IterationErrors.window 6 body with
  | mk ts last =>
    rw [read] at h
    dsimp only at h
    cases obs : statement body ts with
    | none => rw [obs] at h; cases h
    | some facts =>
      rw [obs] at h
      cases h
      exact last.suffix

theorem Isolated.exact_suffix {strict text claim} (h : Isolated strict text claim) :
    ∃ examined, bytes (effective strict text) = examined ++ claim.suffix := by
  obtain ⟨pre, body, all, _, bound⟩ := h
  obtain ⟨used, eq⟩ := (unread bound).witness
  exact ⟨pre ++ used, all.trans ((congrArg (pre ++ ·) eq).trans (List.append_assoc _ _ _).symm)⟩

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


end JsProof.Test262.Negative.FunctionErrors
