import Test262TemporalTypesDuration

/-!
A leading T rules out a date alternative. In the closed HH:MM
production both two-digit fields are mandatory. No choice of the
smaller time components can repair an out-of-range hour or minute.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalTypes
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

def shortClock : Text → Option (Nat × Nat)
  | 84::xs | 116::xs => do
    let (h,58::t) ← ISO.two xs | none
    let (m,[]) ← ISO.two t | none
    return (h,m)
  | _ => none

def impossible (x : Text) : Bool :=
  (shortClock x).any (fun hm => decide (24 ≤ hm.1 ∨ 60 ≤ hm.2))

def NoClock (x : Text) :=
  ∃ h m, shortClock x = some (h,m) ∧
    ∀ t : Time, t.hour = h → t.minute = m → t.valid = false

theorem noClock {x} (bad : impossible x = true) : NoClock x := by
  rw [impossible] at bad
  cases hit : shortClock x with
  | none => rw [hit] at bad; cases bad
  | some hm =>
    obtain ⟨h,m⟩ := hm
    rw [hit] at bad
    have large : 24 ≤ h ∨ 60 ≤ m := of_decide_eq_true bad
    refine ⟨h,m,hit,?_⟩
    intro t hour minute
    rw [Time.valid,hour,minute,decide_eq_false_iff_not]
    intro valid
    rcases large with hh|mm
    · exact Nat.not_le.mpr valid.1 hh
    · exact Nat.not_le.mpr valid.2.1 mm

def invalid (s : Site) (x : Text) :=
  TemporalInvalid.fails s x || (decide (s.family = .time) && impossible x)

def Rejected (s : Site) (x : Text) : Prop :=
  (∃ g, s.goal = some g ∧ ISO.Blocked g x) ∨ (s.family = .time ∧ NoClock x)

theorem rejectText {s x} (ok : invalid s x = true) : Rejected s x := by
  rw [invalid,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  rcases ok with bad|⟨fam,no⟩
  · have blocked := TemporalInvalid.denied bad
    cases eq : s.goal with
    | none => rw [TemporalInvalid.fails,eq] at bad; cases bad
    | some g => exact .inl ⟨g,eq,blocked g eq⟩
  · exact .inr ⟨fam,noClock no⟩

end JsProof.Test262.TemporalTypes
