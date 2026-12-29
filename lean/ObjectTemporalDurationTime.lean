import ObjectTemporalAddResult
import ObjectTemporalRoundWall

/-!
Time-only duration arithmetic. The first nonzero component selects the
largest displayed unit, with nanoseconds as the default for zero. Split
the signed total by division toward zero. The top field is unbounded by
the next larger unit. Prove exact recombination and check the duration bounds
before constructing a result.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.DurationTime
open Rounding (orient)
open ISO.Bounds (nsHour)

def fixed (d : Duration) : Bool := decide (d.years = 0 ∧ d.months = 0 ∧ d.weeks = 0)

def largest (d : Duration) : Nat :=
  if d.days ≠ 0 then 0
  else if d.hours ≠ 0 then 1
  else if d.minutes ≠ 0 then 2
  else if d.seconds ≠ 0 then 3
  else if d.milliseconds ≠ 0 then 4
  else if d.microseconds ≠ 0 then 5
  else 6

def divide (first unit : Nat) (n scale : Int) : Int × Int :=
  if first ≤ unit then (n.tdiv scale,n.tmod scale) else (0,n)

def balance (first : Nat) (n : Int) : Duration :=
  let (days,t) := divide first 0 n nsPerDay
  let (hours,t) := divide first 1 t nsHour
  let (minutes,t) := divide first 2 t (60*nsPerSecond)
  let (seconds,t) := divide first 3 t nsPerSecond
  let (milliseconds,t) := divide first 4 t 1000000
  let (microseconds,nanoseconds) := divide first 5 t 1000
  {days,hours,minutes,seconds,milliseconds,microseconds,nanoseconds}

theorem divide_exact (first unit : Nat) (n scale : Int) :
    (divide first unit n scale).1 * scale + (divide first unit n scale).2 = n := by
  unfold divide
  split
  · change n.tdiv scale * scale + n.tmod scale = n
    rw [Int.add_comm,Int.mul_comm,Int.tmod_add_mul_tdiv]
  · change 0 * scale + n = n
    rw [Int.zero_mul,Int.zero_add]

theorem balance_exact (first : Nat) (n : Int) : (balance first n).normalized = n := by
  dsimp only [balance,Duration.normalized]
  rw [Int.add_mul,Int.add_mul,Int.mul_assoc,Int.mul_assoc _ 60]
  simp only [Int.add_assoc]
  change _ + (_ + (_ + (_ + (_ + (_ + _))))) = n
  rw [divide_exact,divide_exact,divide_exact,divide_exact]
  change _ + ((divide first 1 _ nsHour).1 * nsHour + _) = n
  rw [divide_exact,divide_exact]

def total (a : Duration) (sub : Bool) (b : Duration) :=
  a.normalized + orient sub b.normalized

def sum (a : Duration) (sub : Bool) (b : Duration) : Option Duration :=
  let n := total a sub b
  let d := balance (min (largest a) (largest b)) n
  if a.valid && b.valid && fixed a && fixed b && d.valid
  then some d else none

structure Sum (a : Duration) (sub : Bool) (b d : Duration) : Prop where
  left : a.valid = true
  right : b.valid = true
  timeLeft : fixed a = true
  timeRight : fixed b = true
  valid : d.valid = true
  exact : d.normalized = total a sub b
  shape : d = balance (min (largest a) (largest b)) (total a sub b)

theorem summed {a sub b d} (ok : sum a sub b = some d) : Sum a sub b d := by
  unfold sum at ok
  dsimp only at ok
  split at ok
  · next h =>
    cases ok
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨x,y⟩,u⟩,v⟩,z⟩ := h
    exact ⟨x,y,u,v,z,balance_exact _ _,rfl⟩
  · cases ok

theorem Sum.unique {a sub b d e} (h : Sum a sub b d) (k : Sum a sub b e) : d = e :=
  h.shape.trans k.shape.symm

end JsProof.Objects.Temporal.DurationTime
