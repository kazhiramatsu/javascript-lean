import Test262TemporalFastEnter
import Test262TemporalFieldCopyInput

/-!
Only named, defined fields override the input. ISO month codes can
replace the numeric month. Clamp after merging to account for leap
years and month boundaries. Duration validity is checked jointly.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalFieldCopy
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Site Live Ready New)
open TemporalTypes (Part Clean)
open TemporalHelpers (Helper)
open Rounding (Civil)

def date (xs : Bag) (f : Family) (d : Date) : Date :=
  let year := pick xs f .year d.year
  let month := (code xs f).getD (pick xs f .month d.month).toNat
  Constrain.date ⟨year,month,(pick xs f .day d.day).toNat⟩

def time (xs : Bag) (f : Family) (t : Time) : Time :=
  let value := fun k (old : Nat) => (pick xs f k old).toNat
  Constrain.clock ⟨value .hour t.hour,value .minute t.minute,value .second t.second,
    value .millisecond t.millisecond,value .microsecond t.microsecond,value .nanosecond t.nanosecond⟩

def civil (xs : Bag) (f : Family) (a : Civil) : Civil :=
  ⟨date xs f a.date,time xs f a.time⟩

def duration (xs : Bag) (d : Duration) : Duration :=
  let v := pick xs .duration
  ⟨v .years d.years,v .months d.months,v .weeks d.weeks,v .days d.days,
    v .hours d.hours,v .minutes d.minutes,v .seconds d.seconds,v .milliseconds d.milliseconds,
    v .microseconds d.microseconds,v .nanoseconds d.nanoseconds⟩

def canonical : Payload → Bool
  | .monthDay d => decide (d.year = 1972)
  | .yearMonth d => decide (d.day = 1)
  | _ => true

def change (x : Payload) (xs : Bag) : Option Payload := do
  guard (allowed x.family xs && agrees xs x.family)
  match x with
  | .duration d =>
    let v := duration xs d
    guard v.valid
    return .duration v
  | _ =>
    guard (canonical x)
    let a ← Constrain.toCivil x
    Constrain.finish x.family (civil xs x.family a)

inductive Changed (xs : Bag) : Payload → Payload → Prop where
  | period {d} : (duration xs d).valid = true →
      Changed xs (.duration d) (.duration (duration xs d))
  | component {x y a} : canonical x = true → Constrain.toCivil x = some a →
      Constrain.Returned x.family (civil xs x.family a) y → Changed xs x y

variable {S : Type} {r : Realm} {w t u v z : World S} {i j b : ObjectId}
  {xs : Bag} {k : Part} {f : Family} {x y : Payload} {strict : Bool}

theorem Changed.result (h : Changed xs x y) : y.family = x.family ∧ y.valid = true := by
  cases h with
  | period valid => exact ⟨rfl,valid⟩
  | component _ _ h => exact ⟨h.family,h.valid⟩

theorem changed (ok : change x xs = some y) : Allowed x.family xs ∧ Changed xs x y := by
  unfold change at ok
  obtain ⟨_,h,ok⟩ := Exact.next ok
  refine ⟨checked (TemporalFast.enabled h),?_⟩
  split at ok
  · obtain ⟨_,v,ok⟩ := Exact.next ok
    cases ok
    exact .period (TemporalFast.enabled v)
  · obtain ⟨_,c,ok⟩ := Exact.next ok
    obtain ⟨_,a,ok⟩ := Exact.next ok
    exact .component (TemporalFast.enabled c) a (Constrain.returned_iff.mp ok)

theorem keptYear (d : Date) (f : Family) (unset : read xs .year = .missing) :
    (date xs f d).year = d.year := inherited unset f d.year

theorem keptHour (t : Time) (f : Family) (valid : t.valid = true)
    (unset : read xs .hour = .missing) : (time xs f t).hour = t.hour := by
  change min (pick xs f .hour t.hour).toNat 23 = _
  rw [inherited unset,Int.toNat_natCast]
  exact Nat.min_eq_left (Nat.le_of_lt_succ (of_decide_eq_true valid).1)

theorem keptMonths (d : Duration) (unset : read xs .months = .missing) :
    (duration xs d).months = d.months := inherited unset .duration d.months

theorem constrained (t : Time) (f : Family) (xs : Bag) : (time xs f t).valid = true :=
  Constrain.clock_valid _

end JsProof.Test262.TemporalFieldCopy
