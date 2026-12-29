import ObjectTemporalResolutionUnit
import ObjectTemporalRenderDuration

/-!
The difference, string, sum and comparison share one stored Duration.
The extra microsecond survives in the exact sum. Only rounding the new
slots makes that distinct sum compare equal to the original result.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Wide
open Values (Number Text)

structure Expected where
  micros : Number
  shown : Text
  compared : Number
  deriving Repr, Lean.ToExpr

def tick : Duration := { microseconds := 1 }

def seconds (d : Duration) : Duration := DurationTime.balance 3 d.normalized

def compareTime (a b : Duration) :=
  if a.normalized < b.normalized then Number.ofInt (-1)
  else if a.normalized > b.normalized then Number.ofInt 1
  else Number.ofNat 0

/-- Enforce the restricted, sub-millisecond shape of the inputs to
TemporalDurationToString. No integral date or clock prefix may be lost. -/
def fine (d : Duration) := DurationTime.fixed d && decide (d.days = 0 ∧ d.hours = 0 ∧
  d.minutes = 0 ∧ d.seconds = 0 ∧ d.milliseconds = 0 ∧ d.microseconds ≠ 0)

def matchesAll (d q : Duration) (e : Expected) :=
  fine d && decide (q = d) && (Number.ofInt d.microseconds).sameValue e.micros &&
    decide (Render.durationText .auto (seconds d) = e.shown) &&
    (compareTime q d).sameValue e.compared

def after (d : Duration) (e : Expected) : Bool :=
  (DurationTime.sum d false tick).any fun raw =>
    (Resolution.save raw).any fun q => matchesAll d q e

structure Observed (d : Duration) (e : Expected) : Prop where
  clock : DurationTime.fixed d = true
  fields : d.days = 0 ∧ d.hours = 0 ∧ d.minutes = 0 ∧ d.seconds = 0 ∧
    d.milliseconds = 0 ∧ d.microseconds ≠ 0
  getter : Number.ofInt d.microseconds = e.micros
  exactSeconds : (seconds d).normalized = d.normalized
  render : Render.durationText .auto (seconds d) = e.shown
  added : ∃ raw, DurationTime.Sum d false tick raw ∧
    raw.normalized = d.normalized + 1000 ∧ Resolution.Saved raw d
  compare : compareTime d d = e.compared
  positiveZero : e.compared = Number.ofNat 0

theorem found {x : Option α} {p : α → Bool} (ok : x.any p = true) :
    ∃ v, x = some v ∧ p v = true := by
  cases x with
  | none => cases ok
  | some v => exact ⟨_,rfl,ok⟩

theorem observed {d e} (ok : after d e = true) : Observed d e := by
  obtain ⟨raw,add,ok⟩ := found ok
  obtain ⟨q,save,ok⟩ := found ok
  simp only [matchesAll,fine,Bool.and_eq_true,Number.sameValue,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨clock,fields⟩,eq⟩,get⟩,showing⟩,comparison⟩ := ok
  subst q
  have sum := DurationTime.summed add
  refine ⟨clock,fields,get,DurationTime.balance_exact _ _,showing,
    ⟨raw,sum,sum.exact,Resolution.saved save⟩,comparison,comparison.symm.trans ?_⟩
  simp [compareTime]

/-- The calculation is accepted only when storing the first result
actually loses precision and the nanosecond remainder survives intact. -/
def verify (since : Bool) (a b : Payload) (e : Expected) : Bool :=
  (Resolution.compute since .largest (Resolution.plural .microsecond) a b).any fun d =>
    after d e &&
      (Resolution.raw since a b (.fixed 5)).any fun raw =>
        decide (raw.microseconds ≠ d.microseconds ∧ raw.nanoseconds = d.nanoseconds ∧
          raw.normalized ≠ d.normalized) && decide (Resolution.save raw = some d)

structure Result (since : Bool) (a b : Payload) (e : Expected) (d : Duration) : Prop where
  difference : Resolution.Difference since .largest (Resolution.plural .microsecond) a b d
  loss : ∃ raw, Resolution.Decomposed since a b (.fixed 5) raw ∧
    Resolution.Saved raw d ∧ raw.microseconds ≠ d.microseconds ∧
    raw.nanoseconds = d.nanoseconds ∧ raw.normalized ≠ d.normalized
  remaining : Observed d e

theorem result {since a b e} (ok : verify since a b e = true) :
    ∃ d, Result since a b e d := by
  obtain ⟨d,eval,h⟩ := found ok
  obtain ⟨post,h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨raw,parts,h⟩ := found h
  obtain ⟨loss,saved⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨d,Resolution.computed eval,⟨raw,Resolution.decomposed parts,
    Resolution.saved (of_decide_eq_true saved),of_decide_eq_true loss⟩,observed post⟩

end JsProof.Objects.Temporal.Wide
