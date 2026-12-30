import ObjectAssignPlan
import ObjectTemporalDisplayRoundStep

/-!
Balance wall time before testing the date-time limits. A failed
conversion or ISO parse cannot stand in for the specified RangeError.
Check both the emitted characters and the independently decoded value.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.DisplayRound
open Values (Number Text)
open Rounding (Mode Chosen instant checkedClock Balanced balanced advance)

def finish (m : Mode) (n : Nat) (v : Payload) : Option (Option Payload) :=
  match v with
  | .instant x => some (some (.instant (instant m x (FractionalDigits.step n))))
  | .zonedUTC x => some (some (.zonedUTC (instant m x (FractionalDigits.step n))))
  | .time x => do
    guard (0 ≤ (x.ns : Int) ∧ (x.ns : Int) < nsPerDay)
    return some (.time (← checkedClock (wall m n x)))
  | .dateTime d x => do
    guard (0 ≤ (x.ns : Int) ∧ (x.ns : Int) < nsPerDay)
    let y := wall m n x
    let e ← advance d y
    let t ← checkedClock y
    return if e.dateTime t then some (.dateTime e t) else none
  | _ => none

inductive Result (m : Mode) (n : Nat) : Payload → Option Payload → Prop where
  | epoch {x y} : Chosen (m.unsigned false) x (FractionalDigits.step n) y →
      Result m n (.instant x) (some (.instant y))
  | zoned {x y} : Chosen (m.unsigned false) x (FractionalDigits.step n) y →
      Result m n (.zonedUTC x) (some (.zonedUTC y))
  | clock {x y t} : WallStep m n x y → Balanced y t → Result m n (.time x) (some (.time t))
  | civil {d x y e t} : WallStep m n x y → advance d y = some e → Balanced y t →
      e.dateTime t = true → Result m n (.dateTime d x) (some (.dateTime e t))
  | limit {d x y e t} : WallStep m n x y → advance d y = some e → Balanced y t →
      e.dateTime t = false → Result m n (.dateTime d x) none

theorem finished {m n v y} (ok : finish m n v = some y) : Result m n v y := by
  cases v <;> rw [finish] at ok
  case instant x => cases ok; exact .epoch (epoch_step _ _ _)
  case zonedUTC x => cases ok; exact .zoned (epoch_step _ _ _)
  case time x =>
    obtain ⟨_,g,h⟩ := Assign.bind_some_iff.mp ok
    unfold guard at g
    split at g
    · next day =>
      obtain ⟨t,read,eq⟩ := Assign.bind_some_iff.mp h
      cases eq
      exact .clock (wall_step _ _ day) (balanced read)
    · cases g
  case dateTime d x =>
    obtain ⟨_,g,h⟩ := Assign.bind_some_iff.mp ok
    unfold guard at g
    split at g
    · next day =>
      obtain ⟨e,a,h⟩ := Assign.bind_some_iff.mp h
      obtain ⟨t,b,eq⟩ := Assign.bind_some_iff.mp h
      cases eq
      cases valid : e.dateTime t
      · exact .limit (wall_step _ _ day) a (balanced b) valid
      · exact .civil (wall_step _ _ day) a (balanced b) valid
    · cases g
  all_goals cases ok

def confirm (m : Mode) (n : Nat) (v : Payload) (wanted : Option Text) :=
  match finish m n v,wanted with
  | some (some p),some s => FractionalDigits.matchesISO n p s
  | some none,none => true
  | _,_ => false

inductive Answer (m : Mode) (n : Nat) (v : Payload) : Option Text → Prop where
  | normal {p s} : Result m n v (some p) → FractionalDigits.Encoded n p s →
      Answer m n v (some s)
  | range : Result m n v none → Answer m n v none

theorem confirmed {m n v s} (ok : confirm m n v s = true) : Answer m n v s := by
  unfold confirm at ok
  split at ok
  · next p s h => exact .normal (finished h) (FractionalDigits.encoded ok)
  · next h => exact .range (finished h)
  · cases ok

end JsProof.Objects.Temporal.DisplayRound
