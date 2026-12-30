import ObjectTemporalPrecisionDelta
import ObjectTemporalDurationApply
import ObjectTemporalExactDifference

/-!
GetDifferenceSettings chooses the coarser of the family default and
the smallest requested unit when largestUnit is omitted or auto. Preserve
the unit order, rounding mode and exact validated increment.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.SpanSeries
open Values (Number Text)
open Precision (Fields Settings)
open Options (Measure Field)
open Rounding (Mode Civil orient)
variable {f : Family} {a b x y : Payload} {d : Duration} {since : Bool}

def index : Measure → Nat
  | .year => 0
  | .month => 1
  | .week => 2
  | .day => 3
  | .hour => 4
  | .minute => 5
  | .second => 6
  | .millisecond => 7
  | .microsecond => 8
  | .nanosecond => 9

def wider (u v : Measure) := if index u ≤ index v then u else v

def usual : Family → Option Measure
  | .instant => some .second
  | .time | .zonedDateTime => some .hour
  | .dateTime | .date => some .day
  | .yearMonth => some .year
  | _ => none

structure Units where
  first : Measure
  last : Settings
  deriving Repr, Lean.ToExpr

structure Request where
  largest : Option Text
  rest : Fields
  deriving Repr, Lean.ToExpr

def choose (fallback : Measure) : Option Text → Option Measure
  | none => some fallback
  | some s => if s == Options.ascii "auto" then some fallback else Options.unitName s

def Request.resolve (f : Family) (req : Request) : Option Units := do
  let last ← req.rest.check f
  let initial ← usual f
  let u ← choose (wider initial last.unit) req.largest
  guard (index u ≤ index last.unit)
  return ⟨u,last⟩

structure Selected (f : Family) (r : Request) (u : Units) : Prop where
  precision : Precision.Accepted r.rest f u.last
  unit : ∃ initial, usual f = some initial ∧
    choose (wider initial u.last.unit) r.largest = some u.first
  ordered : index u.first ≤ index u.last.unit

theorem selected {r : Request} {u : Units} (ok : r.resolve f = some u) : Selected f r u := by
  obtain ⟨s,precision,ok⟩ := Exact.next ok
  obtain ⟨initial,first,ok⟩ := Exact.next ok
  obtain ⟨v,chosen,ok⟩ := Exact.next ok
  obtain ⟨_,valid,ok⟩ := Exact.next ok
  cases ok
  unfold guard at valid
  split at valid
  · exact ⟨Precision.accepted precision,⟨_,first,chosen⟩,by assumption⟩
  · cases valid

end JsProof.Objects.Temporal.SpanSeries
