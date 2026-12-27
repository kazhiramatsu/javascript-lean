import ObjectTemporalAnnotations

/-!
Reject only on conditions shared by all six non-duration ISO parse
goals. In particular, a group of digits inside an annotation is never a
seconds fraction. Precision is checked on source digits before rounding
or removal of trailing zeroes. The UTF-16 minus sign is not ASCII '-'.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Temporal.ISO
open Values

def negativeZero : Text → Bool
  | 45::48::48::48::48::48::48::_ => true
  | _ => false

def beginsDigits : Nat → Text → Bool
  | 0,_ => true
  | _+1,[] => false
  | n+1,u::us => decimal u && beginsDigits n us

def excess : Text → Bool
  | [] | 91::_ => false
  | u::us => ((u == 46 || u == 44) && beginsDigits 10 us) || excess us

inductive Cursor where
  | date
  | inside (rev : Text)
  | between

/-- No nesting, missing delimiters, stray ']' or post-annotation text. -/
def notes : Cursor → Text → Option (List Note)
  | .inside _,[] => none
  | _,[] => some []
  | .date,93::_ => none
  | .date,91::xs | .between,91::xs => notes (.inside []) xs
  | .date,_::xs => notes .date xs
  | .between,_::_ => none
  | .inside _,91::_ | .inside [],93::_ => none
  | .inside rev,93::xs => (notes .between xs).map (note rev.reverse :: ·)
  | .inside rev,x::xs => notes (.inside (x::rev)) xs

def inspect (s : Text) : Except Fault State :=
  if s.contains 8722 then .error .character
  else if negativeZero s then .error .negativeYearZero
  else if excess s then .error .fraction
  else match notes .date s with
  | none => .error .brackets
  | some ns => walk {} ns

/-- Common necessary conditions. Other productions still need to check
    the calendar, time zone, date, wall time and required components. -/
structure Possible (s : Text) (ns : List Note) (t : State) : Prop where
  asciiMinus : s.contains 8722 = false
  year : negativeZero s = false
  precision : excess s = false
  structureOK : notes .date s = some ns
  annotations : Accepted {} ns t

theorem possible {s ns t} (h : Possible s ns t) : inspect s = .ok t := by
  rw [inspect,h.asciiMinus,h.year,h.precision,h.structureOK]
  exact walks h.annotations

theorem impossible {s e} (h : inspect s = .error e) :
    ∀ ns t, ¬ Possible s ns t := by
  intro ns t parsed
  rw [possible parsed] at h
  cases h

def rejected (s : Text) : Bool :=
  match inspect s with
  | .error _ => true
  | .ok _ => false

theorem rejected_iff (s : Text) :
    rejected s = true ↔ ∃ e, inspect s = .error e := by
  unfold rejected
  cases inspect s with
  | ok _ =>
    constructor
    · intro h; cases h
    · rintro ⟨_,h⟩; cases h
  | error e => exact ⟨fun _ => ⟨e,rfl⟩,fun _ => rfl⟩

inductive Goal where
  | instant | time | dateTime | yearMonth | monthDay | zonedDateTime
  deriving Repr, DecidableEq, Lean.ToExpr

/-- Abstract the remaining clauses by an arbitrary continuation. This
    computation cannot invoke it when a shared condition has failed. -/
def parseWith {α : Type} (k : Goal → Text → State → Except Fault α)
    (g : Goal) (s : Text) : Except Fault α :=
  match inspect s with
  | .error e => .error e
  | .ok t => k g s t

def Refused (s : Text) : Prop :=
  ∃ e, inspect s = .error e ∧ (∀ ns t, ¬ Possible s ns t) ∧
    ∀ (α : Type) (k : Goal → Text → State → Except Fault α) (g : Goal),
      parseWith k g s = .error e

theorem refused {s : Text} (h : rejected s = true) : Refused s := by
  obtain ⟨e,bad⟩ := (rejected_iff s).mp h
  refine ⟨e,bad,impossible bad,?_⟩
  intro α k g
  rw [parseWith,bad]

/-- DateTimeUTCOffset[~Z] excludes the UTC designator. A letter in a
    time-zone or key/value annotation is not an offset designator. -/
def zulu : Text → Bool
  | [] | 91::_ => false
  | 90::_ | 122::_ => true
  | _::us => zulu us

def Goal.allowsZ : Goal → Bool
  | .instant | .zonedDateTime => true
  | _ => false

def inspectFor (g : Goal) (s : Text) : Except Fault State :=
  if !g.allowsZ && zulu s then .error .utcDesignator else inspect s

def rejects (g : Goal) (s : Text) : Bool :=
  match inspectFor g s with
  | .ok _ => false
  | .error _ => true

def Permitted (g : Goal) (s : Text) (ns : List Note) (t : State) : Prop :=
  (g.allowsZ = true ∨ zulu s = false) ∧ Possible s ns t

theorem permitted {g s ns t} (h : Permitted g s ns t) : inspectFor g s = .ok t := by
  obtain ⟨allowed,parsed⟩ := h
  rw [inspectFor,possible parsed]
  rcases allowed with ok|ok
  · rw [ok]; rfl
  · simp only [ok,Bool.and_false,Bool.false_eq_true,ite_false]

def Blocked (g : Goal) (s : Text) : Prop :=
  ∃ e, inspectFor g s = .error e ∧ (∀ ns t, ¬ Permitted g s ns t) ∧
    (Refused s ∨ (g.allowsZ = false ∧ zulu s = true))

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
      · next h => exact .inr (by simpa only [Bool.and_eq_true,Bool.not_eq_true'] using h)
      · exact .inl (refused ((rejected_iff _).mpr ⟨e,hit⟩))

end JsProof.Objects.Temporal.ISO
