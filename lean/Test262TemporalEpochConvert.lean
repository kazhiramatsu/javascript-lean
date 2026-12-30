import ObjectTemporalExactDifference
import ObjectTemporalEpochKernel
import Test262TemporalLeap
import Test262TemporalRoundObject

/-!
The original UTC coordinate stays in the object and the zone belongs
to the same constructor evaluation. Converting that point selects either
its date, its time or both. Accessors on a resulting UTC value use its
own clock, not the clock of the argument.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalEpoch
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Epoch
open TemporalInvalid (Op Site Realm Live Ready Attempt Fixture)
open TemporalText (Expect Bound)
open GeneratorMeta (key V ascii)
open TemporalRound (Point)
open TemporalLeap (argument permitted invoke useReject Entered Copies)
open Rounding (Civil)

def select (c : Civil) : Family → Option Payload
  | .time => some (.time c.time)
  | .dateTime => some (.dateTime c.date c.time)
  | .date => some (.date c.date)
  | _ => none

def read (f : Family) (p : Point) : Option ISO.Reading := do
  let .zonedUTC n := p.payload | none
  let c ← wall n p.offset
  let v ← select c f
  guard (v.valid = true)
  return ⟨v,.utc⟩

structure Read (f : Family) (p : Point) (v : ISO.Reading) : Prop where
  fields : ∃ n c, p.payload = .zonedUTC n ∧ Local n p.offset c ∧
    select c f = some v.payload
  valid : v.payload.valid = true

variable {f : Family} {p : Point} {v : ISO.Reading}

theorem read_fields (ok : read f p = some v) : Read f p v := by
  unfold read at ok
  split at ok
  next n hit =>
    obtain ⟨c,eq,ok⟩ := Exact.next ok
    obtain ⟨y,chosen,ok⟩ := Exact.next ok
    obtain ⟨_,valid,ok⟩ := Exact.next ok
    cases ok
    exact ⟨⟨_,_,hit,local_time eq,chosen⟩,GeneratorMeta.guarded valid⟩
  next => cases ok

theorem Read.source (h : Read f p v) : p.payload.family = .zonedDateTime := by
  obtain ⟨_,_,eq,_⟩ := h.fields
  rw [eq]; rfl

inductive Expectation where
  | standard (e : Expect)
  | hoursMinutes (hour minute : Int)
  deriving Lean.ToExpr

def Expectation.helper : Expectation → Bool
  | .standard e => e.usesHelper
  | _ => false

def observed (a : ISO.Result) : Expectation → Bool
  | .standard e => TemporalText.matchesAnswer none e a
  | .hoursMinutes h m =>
    match a with
    | .value ⟨.zonedUTC n,.utc⟩ =>
      (Rounding.checkedClock n).any fun t => decide (h = t.hour ∧ m = t.minute)
    | _ => false

theorem hours_minutes {h m n}
    (ok : observed (.value ⟨.zonedUTC n,.utc⟩) (.hoursMinutes h m) = true) :
    ∃ t, Rounding.Balanced n t ∧ h = t.hour ∧ m = t.minute := by
  change (Rounding.checkedClock n).any _ = true at ok
  cases ht : Rounding.checkedClock n <;> rw [ht] at ok
  · cases ok
  · exact ⟨_,Rounding.balanced ht,of_decide_eq_true ok⟩

end JsProof.Test262.TemporalEpoch
