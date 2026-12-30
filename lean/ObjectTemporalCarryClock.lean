import ObjectTemporalCarryMonth

/-!
Round on the exact integer time coordinate. If the largest unit
is year, reconstruct the civil endpoint after the carry. Recompute
the ISO year, month, day and time split at that endpoint.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Carry
open Values (Number Text)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode Civil orient direction)
open Precision (Settings Fields)

open Rounding (scale coordinate signed Display)

def span (m : Mode) (unit : Measure) (inc : Nat) (a b : Payload) : Option Int := do
  let k ← scale unit
  let x ← coordinate a
  let y ← coordinate b
  return signed m (y-x) (k * inc)

structure Rounded (m : Mode) (unit : Measure) (inc : Nat) (a b : Payload) (n : Int) : Prop where
  coordinate : ∃ k x y, scale unit = some k ∧ Rounding.coordinate a = some x ∧
    Rounding.coordinate b = some y ∧ Rounding.Difference m (y-x) (k * inc) n

theorem rounded {m unit inc a b n} (pos : 0 < inc)
    (ok : span m unit inc a b = some n) : Rounded m unit inc a b n := by
  unfold span at ok
  obtain ⟨k,h,ok⟩ := Exact.next ok
  obtain ⟨x,le,ok⟩ := Exact.next ok
  obtain ⟨y,ri,ok⟩ := Exact.next ok
  cases ok
  have positive : 0 < k * (inc : Int) := Int.mul_pos (Rounding.positive h) (Int.ofNat_lt.mpr pos)
  exact ⟨_,_,_,h,le,ri,(Rounding.signed_iff positive).mp rfl⟩

def layout : Measure → Option Rounding.Form
  | .week => some .weeks
  | .day => some .days
  | .hour => some .hours
  | .second => some .seconds
  | _ => none

def arrange (since : Bool) (large : Measure) (a : Payload) (n : Int) : Option Duration := do
  if large = .year then
    let x ← Rounding.civil a
    guard (decide (x.date.day ≤ 28))
    let y ← Rounding.utc (x.epoch + n)
    Exact.calendar since x y
  else
    let f ← layout large
    Rounding.display f (orient since n)

inductive Arranged (since : Bool) (large : Measure) (a : Payload) (n : Int)
    (d : Duration) : Prop where
  | calendar {x y : Civil} : large = .year → Rounding.civil a = some x → x.date.day ≤ 28 →
      y.date.dateTime y.time = true → y.epoch = x.epoch + n → Exact.Calendar since x y d →
      Arranged since large a n d
  | fixed : layout large = some f → Display f (orient since n) d → Arranged since large a n d

theorem arranged {since large a n d} (ok : arrange since large a n = some d) :
    Arranged since large a n d := by
  unfold arrange at ok
  split at ok
  · next years =>
    obtain ⟨x,start,ok⟩ := Exact.next ok
    obtain ⟨_,safe,ok⟩ := Exact.next ok
    obtain ⟨y,goal,ok⟩ := Exact.next ok
    obtain ⟨valid,exactEpoch⟩ := Rounding.utc_exact goal
    exact .calendar years start (of_decide_eq_true (Resolution.guard_true safe)) valid exactEpoch (Exact.exact_calendar ok)
  · obtain ⟨f,shape,res⟩ := Exact.next ok
    exact .fixed shape (Rounding.displayed res)

end JsProof.Objects.Temporal.Carry
