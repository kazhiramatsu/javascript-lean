import Test262TemporalInfinityLex
import Test262TemporalDistance
import ObjectIntlTagOrderEntries

/-!
Duration tables for Chinese and Dangi calendars. The result member is
evaluated as a data literal but never read by the loop. Compute the end
from the start and a signed duration. Clocks default to midnight and the
zoned variant uses UTC throughout the calculation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarDelta
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open Objects.Temporal.Civil.Shift (Amount)
open Objects.Temporal.Options (Measure)
open TemporalMerge (Params)

abbrev Tokens := TemporalLex.Tokens

abbrev lexAll := TemporalInfinity.lexAll

structure Row where
  largest : Measure
  amount : Amount
  unused : Civil.Fields
  start : Civil.Fields
  deriving Lean.ToExpr

structure Program where
  params : Params
  since : Bool
  rows : List Row
  deriving Lean.ToExpr

def name (u : Measure) := u.name ++ "s"

def key (row : Row) := GeneratorMeta.ascii (name row.largest)

def payload (k : CalendarYear.Kind) (v : DateValue) : Payload :=
  let d := v.place.date v.calendarYear
  match k with
  | .date => .date d
  | .dateTime => .dateTime d {}
  | .yearMonth => .yearMonth d
  | .zoned => .zonedUTC (d.utc {})

def allowed (s : Civil.System) : Bool :=
  match s with
  | .chinese | .dangi => true
  | _ => false

def testRow (p : Params) (back : Bool) (r : Row) : Bool :=
  match Civil.createDate p.system p.kind r.start with
  | none => false
  | some a =>
    let d := r.amount.orient back
    match Shift.perform p.system p.kind a d false false with
    | some (.normal b) =>
      r.amount.allowed p.kind && (payload p.kind a).valid && (payload p.kind b).valid &&
        decide (Difference.compute p.system p.kind back a b r.largest = some r.amount)
    | _ => false

end JsProof.Test262.TemporalLunarDelta
