import ObjectDateMethod
import ObjectTemporalRoundCivil

/-!
ECMA-262 (2025) §§21.4.1, 21.4.2 in a UTC host. Date months are
zero-based. Normalize month overflow with Euclidean division and let
the remaining fields carry across days. Only construction with multiple
numeric arguments applies MakeFullYear. All accepted input components
and intermediate millisecond counts must be exact binary64 integers.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Dates

open Temporal (beforeYear beforeMonth)
open Temporal.Rounding (Civil utc utc_exact)

def dayMs : Int := 86400000

def exact (n : Int) : Bool :=
  decide (-9007199254740991 ≤ n ∧ n ≤ 9007199254740991)

structure Parts where
  year : Int
  month : Int
  day : Int := 1
  hour : Int := 0
  minute : Int := 0
  second : Int := 0
  ms : Int := 0
  deriving Repr, Lean.ToExpr

def fullYear (y : Int) := if 0 ≤ y ∧ y ≤ 99 then 1900 + y else y

def Parts.makeDay (p : Parts) : Int :=
  let y := p.year + p.month / 12
  let m := (p.month % 12).toNat + 1
  beforeYear y + beforeMonth y m + p.day - 1

def Parts.makeTime (p : Parts) : Int :=
  p.hour * 3600000 + p.minute * 60000 + p.second * 1000 + p.ms

-- MakeTime (§21.4.1.27) has three products and three ordered sums.
-- Checking only the final sum would miss rounding before cancellation.
def Parts.timeExact (p : Parts) : Bool :=
  let h := p.hour * 3600000
  let m := p.minute * 60000
  let s := p.second * 1000
  exact p.hour && exact p.minute && exact p.second && exact p.ms &&
    exact h && exact m && exact s && exact (h + m) && exact (h + m + s) && exact p.makeTime

def Parts.within (p : Parts) : Bool :=
  decide (p.year.natAbs ≤ 280000 ∧ p.month.natAbs ≤ 240 ∧ p.day.natAbs ≤ 10000) &&
    p.timeExact

theorem Parts.exactTime {p : Parts} (ok : p.within = true) :
    let h := p.hour * 3600000
    let m := p.minute * 60000
    let s := p.second * 1000
    exact h = true ∧ exact m = true ∧ exact s = true ∧ exact (h + m) = true ∧
      exact (h + m + s) = true ∧ exact p.makeTime = true := by
  have h := (Bool.and_eq_true_iff.mp ok).2
  rw [timeExact] at h
  dsimp only at h
  rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨_,a⟩,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  exact ⟨a,b,c,d,e,f⟩

def Parts.make (p : Parts) : Option Epoch :=
  let day := p.makeDay * dayMs
  let n := day + p.makeTime
  if p.within && exact day && exact n then some (Epoch.clip n) else none

theorem Parts.made {p : Parts} {e} (ok : p.make = some e) :
    p.within = true ∧ exact (p.makeDay * dayMs) = true ∧
    exact (p.makeDay * dayMs + p.makeTime) = true ∧
    e = Epoch.clip (p.makeDay * dayMs + p.makeTime) ∧ e.Valid := by
  unfold make at ok
  dsimp only at ok
  split at ok
  · next h =>
    cases ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp a
    exact ⟨x,y,b,rfl,Epoch.clipped _⟩
  · cases ok

def Parts.ofCivil (c : Civil) : Parts :=
  ⟨c.date.year,c.date.month - (1:Int),c.date.day,c.time.hour,c.time.minute,
    c.time.second,c.time.millisecond⟩

def Parts.field (p : Parts) (time : Int) : Field → Int
  | .date => p.day
  | .day => (time / dayMs + 4) % 7
  | .fullYear => p.year
  | .hours => p.hour
  | .milliseconds => p.ms
  | .minutes => p.minute
  | .month => p.month
  | .seconds => p.second

def decompose (time : Int) : Option Parts := do
  let c ← utc (time * 1000000)
  guard (c.time.microsecond == 0 && c.time.nanosecond == 0)
  return Parts.ofCivil c

theorem decomposed {time p} (ok : decompose time = some p) :
    ∃ c : Civil, c.date.dateTime c.time = true ∧ c.epoch = time * 1000000 ∧
      c.time.microsecond = 0 ∧ c.time.nanosecond = 0 ∧ p = Parts.ofCivil c := by
  cases found : utc (time * 1000000) with
  | none => rw [decompose,found] at ok; cases ok
  | some c =>
    rw [decompose,found] at ok
    change (do guard (c.time.microsecond == 0 && c.time.nanosecond == 0)
               pure (Parts.ofCivil c)) = some p at ok
    cases h : c.time.microsecond == 0 && c.time.nanosecond == 0 with
    | false => rw [h] at ok; cases ok
    | true =>
      rw [h] at ok
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      exact ⟨c,(utc_exact found).1,(utc_exact found).2,Nat.eq_of_beq_eq_true a,
        Nat.eq_of_beq_eq_true b,(Option.some.inj ok).symm⟩

end JsProof.Objects.Dates
