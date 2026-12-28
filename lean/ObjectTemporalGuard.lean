import ObjectTemporalTags

/-!
DateTimeUTCOffset is a suffix of a time. A bare date cannot
carry one, even if the receiving operation would drop the offset.
Short month-days and year-months without a reference year or day
can only carry an ISO calendar annotation.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Temporal.ISO
open Values

def startsOffset : Text → Bool
  | 43::_ | 45::_ | 90::_ | 122::_ => true
  | _ => false

def monthDayRest (s : Text) : Option Text := do
  let digits := match s with
    | 45::45::t => t
    | _ => s
  let (_,45::t) ← two digits | none
  let (_,rest) ← two t
  return rest

def shortTail (g : Goal) (s : Text) : Option Text :=
  match g with
  | .yearMonth => (yearMonth s).map Prod.snd
  | .monthDay => monthDayRest s
  | _ => none

def lowerASCII (x : Nat) : Nat := if 65 ≤ x ∧ x ≤ 90 then x+32 else x

def nonISO (s : Text) : Bool :=
  match tags {} .date s with
  | some a => decide ((a.calendar.getD isoId).map lowerASCII ≠ isoId)
  | none => false

/-- A minus after YYYY-MM might introduce the day. Do not decide that
    production as a short date. No such ambiguity follows a full date. -/
def badSuffix (g : Goal) (s : Text) : Bool :=
  match date s with
  | some (_,tail) => startsOffset tail
  | none =>
    match shortTail g s with
    | some (91::_) => nonISO s
    | some (43::_) | some (90::_) | some (122::_) => true
    | _ => false

theorem missing_time {s d tail} (hit : date s = some (d,tail))
    (offset : startsOffset tail = true) (g : Goal) : badSuffix g s = true := by
  rw [badSuffix,hit]
  exact offset

theorem short_calendar {g s rest} (hit : shortTail g s = some (91::rest))
    (short : date s = none) (named : nonISO s = true) : badSuffix g s = true := by
  rw [badSuffix,short,hit]
  exact named

/-- An annotation never supplies the required date or time. This
    condition depends only on the first input code unit. -/
def noBody : Text → Bool
  | [] | 91::_ => true
  | _ => false

theorem empty_fields (g : Goal) : fields g [] = none := by
  cases g <;> rfl

def inspectFor (g : Goal) (s : Text) : Except Fault State :=
  if noBody s then .error .missingBody
  else if !g.allowsZ && zulu s then .error .utcDesignator
  else if badSuffix g s then .error .dateSuffix
  else inspect s

def rejects (g : Goal) (s : Text) : Bool :=
  match inspectFor g s with
  | .ok _ => false
  | .error _ => true

def Permitted (g : Goal) (s : Text) (ns : List Note) (t : State) : Prop :=
  noBody s = false ∧ (g.allowsZ = true ∨ zulu s = false) ∧ badSuffix g s = false ∧ Possible s ns t

theorem permitted {g s ns t} (h : Permitted g s ns t) : inspectFor g s = .ok t := by
  obtain ⟨body,allowed,suffix,parsed⟩ := h
  rw [inspectFor,body,suffix,possible parsed]
  rcases allowed with ok|ok
  · rw [ok]; rfl
  · simp only [ok,Bool.and_false,Bool.false_eq_true,ite_false]

def Blocked (g : Goal) (s : Text) : Prop :=
  ∃ e, inspectFor g s = .error e ∧ (∀ ns t, ¬ Permitted g s ns t) ∧
    (noBody s = true ∨ Refused s ∨ (g.allowsZ = false ∧ zulu s = true) ∨ badSuffix g s = true)

theorem blocked {g s} (ok : rejects g s = true) : Blocked g s := by
  rw [rejects] at ok
  cases hit : inspectFor g s with
  | ok _ => rw [hit] at ok; cases ok
  | error e =>
    refine ⟨e,hit,?_,?_⟩
    · intro ns t parsed
      rw [permitted parsed] at hit
      cases hit
    · unfold inspectFor at hit
      split at hit
      · next h => exact .inl h
      · refine .inr ?_
        split at hit
        · next h => exact .inr (.inl (by simpa only [Bool.and_eq_true,Bool.not_eq_true'] using h))
        · split at hit
          · next bad => exact .inr (.inr bad)
          · exact .inl (refused ((rejected_iff _).mpr ⟨e,hit⟩))

theorem no_body_blocked {s : Text} (h : noBody s = true) (g : Goal) : Blocked g s := by
  apply blocked
  rw [rejects,inspectFor,h]
  rfl

end JsProof.Objects.Temporal.ISO
