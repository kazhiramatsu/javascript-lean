import TestNegativeTargetsRead

set_option backward.match.sparseCases false

namespace JsProof.Test262.Negative.Targets

def inspect (strict : Bool) (text : String) : Option (Use × Target) := do
  let ts ← lex (effective strict text)
  let (use, lhs) ← subject strict ts
  return (use, ← readTarget use lhs)

def check (strict : Bool) (text : String) : Option Reason :=
  match inspect strict text with
  | none => none
  | some (use, target) =>
    if invalid strict use target then some .invalidAssignment else none

def rejects (strict : Bool) (text : String) : Bool := (check strict text).isSome

/-- Full raw-source binding and a positive target grammar derivation. -/
def Isolated (strict : Bool) (text : String) (use : Use) (target : Target) : Prop :=
  let data := bytes (effective strict text)
  ascii data = true ∧ ∃ ts lhs, Scanned data ts ∧ subject strict ts = some (use, lhs) ∧
    Spelling lhs target ∧ unambiguous use target = true

def SyntaxError (strict : Bool) (text : String) : Prop :=
  ∃ use target, Isolated strict text use target ∧ ¬ Permitted strict use target

theorem inspect_sound {strict text use target}
    (h : inspect strict text = some (use, target)) : Isolated strict text use target := by
  unfold inspect at h
  cases result : lex (effective strict text) with
  | none => rw [result] at h; cases h
  | some ts =>
    rw [result] at h
    change (subject strict ts).bind (fun (kind, lhs) =>
      (readTarget kind lhs).bind (fun t => some (kind, t))) = some (use, target) at h
    cases iso : subject strict ts with
    | none => rw [iso] at h; cases h
    | some p =>
      obtain ⟨kind, lhs⟩ := p
      rw [iso] at h
      change (readTarget kind lhs).bind (fun t => some (kind, t)) = some (use, target) at h
      cases seen : readTarget kind lhs with
      | none => rw [seen] at h; cases h
      | some dest =>
        rw [seen] at h
        cases h
        obtain ⟨ascii, full⟩ := lex_sound result
        exact ⟨ascii, ts, lhs, full, iso, readTarget_sound seen⟩

theorem explains {strict text reason} (h : check strict text = some reason) :
    reason = .invalidAssignment ∧ ∃ use target,
      Isolated strict text use target ∧ invalid strict use target = true := by
  unfold check at h
  cases found : inspect strict text with
  | none => rw [found] at h; cases h
  | some p =>
    obtain ⟨use, target⟩ := p
    rw [found] at h
    change (if invalid strict use target then some Reason.invalidAssignment else none) =
      some reason at h
    split at h
    · cases h
      exact ⟨rfl, use, target, inspect_sound found, by assumption⟩
    · cases h

theorem sound {strict text reason} (h : check strict text = some reason) :
    SyntaxError strict text := by
  obtain ⟨_, use, target, iso, bad⟩ := explains h
  exact ⟨use, target, iso, invalid_sound bad⟩

theorem rejects_sound {strict text} (h : rejects strict text = true) :
    SyntaxError strict text := by
  unfold rejects at h
  cases found : check strict text with
  | none => rw [found] at h; cases h
  | some _ => exact sound found

theorem SyntaxError.excludes {strict text} (bad : SyntaxError strict text)
    (Script : Bool → String → Prop)
    (necessary : ∀ s t use target,
      Script s t → Isolated s t use target → Permitted s use target) :
    ¬ Script strict text := by
  obtain ⟨use, target, iso, bad⟩ := bad
  intro script
  exact bad (necessary strict text use target script iso)

end JsProof.Test262.Negative.Targets
