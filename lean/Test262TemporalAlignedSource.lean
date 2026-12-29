import ObjectTemporalAlignedKernel
import Test262TemporalCarry
import Test262TemporalInfinityLex

/-!
Constructor operands use the same primitive conversions as ordinary
rounding. A UTC string has a full date, a clock, an explicit zero
offset and the matching named zone. Nonzero offsets are excluded.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalAligned
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open Objects.Temporal.Resolution (Side)
open TemporalPrecision (Bag Pristine Seen)
open TemporalDelta (Pair site)
open TemporalRound (Held Created)
open GeneratorMeta (V key ascii)
open Objects.Temporal.Carry (Params Config)

inductive Source where
  | input (x : Input)
  | utc (raw : Text)
  deriving Lean.ToExpr, Repr

def Source.family : Source → Family
  | .input x => x.family
  | .utc _ => .zonedDateTime

def Source.point : Source → Option Point
  | .input x => do
    let p ← TemporalRound.prepare x
    guard (decide (p.offset = 0))
    return p
  | .utc raw => do
    let (day,84::tail) ← ISO.date raw | none
    let (time,left) ← ISO.clock true tail
    guard (decide (left = ascii "+00:00[UTC]"))
    let p := Payload.zonedUTC (day.utc time)
    guard (day.dateTime time && p.valid)
    return ⟨p,0⟩

inductive Decodes : Source → Point → Prop where
  | input : TemporalRound.Converted x p → Decodes (.input x) p
  | utc : ISO.date raw = some (day,84::tail) →
      ISO.clock true tail = some (time,ascii "+00:00[UTC]") →
      day.dateTime time = true →
      Decodes (.utc raw) ⟨.zonedUTC (day.utc time),0⟩

structure Built (x : Source) (p : Point) : Prop where
  read : Decodes x p
  family : p.payload.family = x.family
  valid : p.payload.valid = true
  offset : p.offset = 0

theorem built {x : Source} {p} (ok : x.point = some p) : Built x p := by
  cases x with
  | input x =>
    rw [Source.point] at ok
    obtain ⟨u,h,ok⟩ := Exact.next ok
    obtain ⟨_,g,ok⟩ := Exact.next ok
    cases ok
    have c := TemporalRound.converted h
    exact ⟨.input c,c.family,c.valid,of_decide_eq_true (Resolution.guard_true g)⟩
  | utc raw =>
    rw [Source.point] at ok
    obtain ⟨⟨day,rest⟩,d,ok⟩ := Exact.next ok
    cases rest with
    | nil => cases ok
    | cons ch tail =>
      split at ok
      · next h =>
        rw [h] at d
        obtain ⟨⟨time,left⟩,t,ok⟩ := Exact.next ok
        obtain ⟨_,g,ok⟩ := Exact.next ok
        obtain ⟨_,v,ok⟩ := Exact.next ok
        cases ok
        have u := of_decide_eq_true (Resolution.guard_true g)
        subst left
        obtain ⟨wall,valid⟩ := Bool.and_eq_true_iff.mp (Resolution.guard_true v)
        exact ⟨.utc d t wall,rfl,valid,rfl⟩
      · cases ok

end JsProof.Test262.TemporalAligned
