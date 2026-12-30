import ObjectTemporalPrecisionStep

/-!
ValidateTemporalRoundingIncrement follows the read of the bounded
integer. Instant uses the number of units in one day, inclusive.
Wall clocks use the next larger unit, exclusive, except for days.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.RoundGuard
open Values (Number Text)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode step)

structure Ceiling where
  dividend : Nat
  inclusive : Bool
  deriving DecidableEq, Repr, Lean.ToExpr

def Ceiling.cap (c : Ceiling) := if c.inclusive then c.dividend else c.dividend - 1

def Ceiling.accept (c : Ceiling) (n : Nat) :=
  decide (1 ≤ n ∧ n ≤ c.cap ∧ c.dividend % n = 0)

def perDay : Measure → Option Nat
  | .hour => some 24
  | .minute => some 1440
  | .second => some 86400
  | .millisecond => some 86400000
  | .microsecond => some 86400000000
  | .nanosecond => some 86400000000000
  | _ => none

def supported (f : Family) :=
  decide (f = .instant ∨ f = .time ∨ f = .dateTime ∨ f = .zonedDateTime)

def limit (f : Family) (u : Measure) : Option Ceiling :=
  if f = .instant then (perDay u).map (fun d => ⟨d,true⟩)
  else if !supported f then none
  else if u = .day ∧ f ≠ .time then some ⟨1,true⟩
  else (Precision.radix u).map (fun d => ⟨d,false⟩)

variable {f : Family} {u : Measure} {n d : Nat} {c : Ceiling}

theorem solar {k : Int} (s : step u = some k) (ok : perDay u = some d) :
    k * (d : Int) = nsPerDay := by
  cases u <;> cases s <;> cases ok <;> decide

theorem window {k : Int} (s : step u = some k) (ok : Precision.radix u = some d) :
    k * (d : Int) = Rounding.window u := by
  cases u <;> cases s <;> cases ok <;> decide

theorem admitted (ok : c.accept n = true) : 0 < n ∧ n ≤ c.cap ∧ n ∣ c.dividend := by
  rw [Ceiling.accept,decide_eq_true_eq] at ok
  exact ⟨ok.1,ok.2.1,Nat.dvd_of_mod_eq_zero ok.2.2⟩

theorem exclusion (ok : c.accept n = false) :
    n = 0 ∨ c.cap < n ∨ c.dividend % n ≠ 0 := by
  by_cases zero : n = 0
  · exact .inl zero
  right
  by_cases big : c.cap < n
  · exact .inl big
  right
  intro divides
  have valid : c.accept n = true := decide_eq_true
    ⟨Nat.pos_of_ne_zero zero,Nat.le_of_not_gt big,divides⟩
  rw [valid] at ok
  cases ok

theorem plain_excludes_top (size : Precision.radix u = some d)
    (here : f = .time ∨ f = .dateTime ∨ f = .zonedDateTime) :
    (limit f u).any (fun m => m.accept d) = false := by
  rcases here with rfl | rfl | rfl <;> cases u <;> cases size <;> decide

theorem different_seconds :
    (limit .instant .second).any (fun m => m.accept 8) = true ∧
    (limit .time .second).any (fun m => m.accept 8) = false ∧
    (limit .instant .second).any (fun m => m.accept 86400) = true ∧
    (limit .instant .second).any (fun m => m.accept 7) = false := by decide

end JsProof.Objects.Temporal.RoundGuard
