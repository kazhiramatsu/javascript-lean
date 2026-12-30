import Test262DateRoundingClock
import Test262DateStatic

/-! MakeDay §21.4.1.28 through the non-finite normalized year branch.
The admitted operands are finite integral binary64 values outside the
short-year adjustment for the year operand. Neither needs to be safe
as an integer. Floor the mathematical month quotient before rounding. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option maxHeartbeats 2100000
namespace JsProof.Test262.DateCarryOverflow
open Objects Dates
open Values (Number)
open GeneratorMeta (key V)
open DateStatic.Example (table)
set_option exponentiation.threshold 4096

def neg (z : Int) := decide (z < 0)
def cast (z : Int) := Decimal.ofRatio (neg z) z.natAbs 1

def integer (x : Number) : Option Int :=
  match DateFields.truncate x with
  | .invalid => none
  | .finite n =>
    if x.finiteUnits = some (neg n,n.natAbs * 2^1074) ∧ cast n = some x then some n else none

structure Integral (x : Number) (z : Int) : Prop where
  truncate : DateFields.truncate x = .finite z
  units : x.finiteUnits = some (neg z,z.natAbs * 2^1074)
  round : Decimal.Rounded (neg z) z.natAbs 1 x
  finite : x.isFinite = true

theorem integral {x z} (ok : integer x = some z) : Integral x z := by
  unfold integer at ok
  cases t : DateFields.truncate x with
  | invalid => rw [t] at ok; cases ok
  | finite n =>
    rw [t] at ok
    change (if x.finiteUnits = some (neg n,n.natAbs * 2^1074) ∧ cast n = some x
      then some n else none) = some z at ok
    split at ok
    · next both =>
      cases ok
      exact ⟨t,both.1,(Decimal.ofRatio_iff _ _ _ _).mp both.2,
        (Number.finiteUnits_iff x).mp (by rw [both.1];rfl)⟩
    · cases ok

def normalize (year month : Number) : Option Number := do
  let y ← integer year
  let m ← integer month
  guard (fullYear y = y)
  let carry ← cast (m / 12)
  ObjectBox.numeric false year carry

structure Normalized (year month out : Number) : Prop where
  terms : ∃ y m c, Integral year y ∧ Integral month m ∧ fullYear y = y ∧
    Decimal.Rounded (neg (m / 12)) (m / 12).natAbs 1 c ∧ DateRounding.Addition year c out

theorem normalized {year month out} (h : normalize year month = some out) :
    Normalized year month out := by
  unfold normalize at h
  obtain ⟨y,a,h⟩ := Assign.bind_some_iff.mp h
  obtain ⟨m,b,h⟩ := Assign.bind_some_iff.mp h
  by_cases full : fullYear y = y
  · rw [guard,ite_eq_left full] at h
    change (cast (m / 12)).bind (ObjectBox.numeric false year) = some out at h
    obtain ⟨c,r,add⟩ := Assign.bind_some_iff.mp h
    exact ⟨y,m,c,integral a,integral b,full,(Decimal.ofRatio_iff _ _ _ _).mp r,
      DateRounding.addition add⟩
  · rw [guard,ite_eq_right full] at h
    cases h

def overflow (year month : Number) : Bool :=
  match normalize year month with
  | some x => !x.isFinite
  | none => false

inductive MakeDay (year month date : Number) : Number → Prop where
  | nonfiniteYear : date.isFinite = true → Normalized year month result →
      result.isFinite = false → MakeDay year month date .nan

theorem invalid {year month} (ok : overflow year month = true) :
    MakeDay year month (.ofNat 1) .nan := by
  unfold overflow at ok
  cases visit : normalize year month with
  | none => rw [visit] at ok; cases ok
  | some value =>
    rw [visit] at ok
    change (!value.isFinite) = true at ok
    rw [Bool.not_eq_true'] at ok
    exact .nonfiniteYear rfl (normalized visit) ok

end JsProof.Test262.DateCarryOverflow
