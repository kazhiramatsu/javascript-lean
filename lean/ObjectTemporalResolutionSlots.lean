import ObjectTemporalDurationLiteral
import ObjectTemporalDurationTime
import ObjectTemporalExactDifference

/-!
CreateTemporalDuration converts each component independently by
ℝ(𝔽(n)). Balancing uses exact integers and precedes these conversions.
A large component can change while the smaller components stay put.
Restrict the result to durations representable by the slot model.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Resolution
open Values (Number Text)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)

/-- Round the magnitude to an integral binary64 value before restoring
the sign. Zero never acquires a negative sign in a Duration slot. -/
def field (n : Int) : Option Int := do
  let m ← DurationLiteral.integer n.natAbs
  return Rounding.orient (decide (n < 0)) m

def Captured (n q : Int) : Prop :=
  ∃ k : Nat, (Number.ofNat n.natAbs).finiteUnits = some (false,k * 2^1074) ∧
    q = Rounding.orient (decide (n < 0)) k

theorem captured {n q} (ok : field n = some q) : Captured n q := by
  unfold field at ok
  obtain ⟨k,h,r⟩ := Exact.next ok
  cases r
  exact ⟨k,DurationLiteral.number h,rfl⟩

theorem Captured.unique {n q q'} (a : Captured n q) (b : Captured n q') : q = q' := by
  obtain ⟨k,u,rfl⟩ := a
  obtain ⟨j,v,rfl⟩ := b
  have eq := (Prod.mk.inj (Option.some.inj (u.symm.trans v))).2
  have := Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2^1074) eq
  rw [this]

theorem safe {n : Int} (small : n.natAbs ≤ 2^53) : field n = some n := by
  unfold field DurationLiteral.integer
  rw [ite_eq_left small]
  change some (Rounding.orient (decide (n < 0)) (↑n.natAbs)) = some n
  cases n with
  | ofNat n =>
    have h : ¬ (Int.ofNat n < 0) := Int.not_lt.mpr (Int.natCast_nonneg _)
    rw [Rounding.orient,decide_eq_false h,ite_eq_right (by decide)]
    rfl
  | negSucc n =>
    rw [Rounding.orient,decide_eq_true (Int.negSucc_lt_zero n),ite_eq_left rfl]
    rfl

def save (d : Duration) : Option Duration := do
  guard d.valid
  let years ← field d.years
  let months ← field d.months
  let weeks ← field d.weeks
  let days ← field d.days
  let hours ← field d.hours
  let minutes ← field d.minutes
  let seconds ← field d.seconds
  let milliseconds ← field d.milliseconds
  let microseconds ← field d.microseconds
  let nanoseconds ← field d.nanoseconds
  let result : Duration := ⟨years,months,weeks,days,hours,minutes,seconds,
    milliseconds,microseconds,nanoseconds⟩
  guard result.valid
  return result

structure Saved (d t : Duration) : Prop where
  input : d.valid = true
  years : Captured d.years t.years
  months : Captured d.months t.months
  weeks : Captured d.weeks t.weeks
  days : Captured d.days t.days
  hours : Captured d.hours t.hours
  minutes : Captured d.minutes t.minutes
  seconds : Captured d.seconds t.seconds
  milliseconds : Captured d.milliseconds t.milliseconds
  microseconds : Captured d.microseconds t.microseconds
  nanoseconds : Captured d.nanoseconds t.nanoseconds
  output : t.valid = true

theorem guard_true {b : Bool} (ok : guard (b = true) = some q) : b = true := by
  cases b <;> cases ok
  rfl

theorem saved {d t} (ok : save d = some t) : Saved d t := by
  unfold save at ok
  obtain ⟨_,valid,ok⟩ := Exact.next ok
  obtain ⟨_,h0,ok⟩ := Exact.next ok
  obtain ⟨_,h1,ok⟩ := Exact.next ok
  obtain ⟨_,h2,ok⟩ := Exact.next ok
  obtain ⟨_,h3,ok⟩ := Exact.next ok
  obtain ⟨_,h4,ok⟩ := Exact.next ok
  obtain ⟨_,h5,ok⟩ := Exact.next ok
  obtain ⟨_,h6,ok⟩ := Exact.next ok
  obtain ⟨_,h7,ok⟩ := Exact.next ok
  obtain ⟨_,h8,ok⟩ := Exact.next ok
  obtain ⟨_,h9,ok⟩ := Exact.next ok
  obtain ⟨_,result,last⟩ := Exact.next ok
  cases last
  exact ⟨guard_true valid,captured h0,captured h1,captured h2,captured h3,
    captured h4,captured h5,captured h6,captured h7,captured h8,captured h9,
    guard_true result⟩

end JsProof.Objects.Temporal.Resolution
