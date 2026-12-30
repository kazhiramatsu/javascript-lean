import ObjectTemporalSpanSeriesCalendar

/-!
Calendar units require matching zone identifiers in the fixed-offset
fragment. For a time-unit result both epoch coordinates may be used
directly. A missing derivation never produces a duration.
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
variable {u : Units} {k n : Int} {s t : Civil}

def compute (since : Bool) (u : Units) (left right : Int) (a b : Payload) : Option Duration := do
  guard (a.family = b.family ∧ (u.first.date = true → left = right))
  if index u.first < index .week then calendar since u left a b
  else fixed since u a b

structure Result (since : Bool) (u : Units) (left right : Int)
    (a b : Payload) (d : Duration) : Prop where
  same : a.family = b.family
  dateZone : u.first.date = true → left = right
  valid : d.valid = true
  method : Calendar since u left a b d ∨ Fixed since u a b d

theorem result {left right : Int} (positive : 1 ≤ u.last.increment)
    (ok : compute since u left right a b = some d) : Result since u left right a b d := by
  obtain ⟨_,allowed,ok⟩ := Exact.next ok
  unfold guard at allowed
  split at allowed <;> try cases allowed
  rename_i good
  split at ok
  · have data := calendar_correct ok
    exact ⟨good.1,good.2,data.valid,.inl data⟩
  · have data := fixed_correct positive ok
    exact ⟨good.1,good.2,data.valid,.inr data⟩

end JsProof.Objects.Temporal.SpanSeries
