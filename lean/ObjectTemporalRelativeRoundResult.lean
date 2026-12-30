import ObjectTemporalRelativeRoundWindow

/-!
First measure the endpoint from midnight. The rounding fragment supports
calendar years and months, plus the case where week or finer rounding
retains the already established year and month displacement.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.RelativeRound
open Values (Number Text)
open Options (Measure Field)
open Rounding (Mode Civil)
variable {a b : Civil} {d e : Duration} {m : Mode} {u : Measure} {h k : Int}

def tail (m : Mode) (u : Measure) (a : Civil) (d : Duration) : Option Duration := do
  let scale ← Rounding.scale u
  let n := Rounding.signed m d.normalized scale
  let result ← finish u a d n
  guard (result.valid && decide (headMonths result = headMonths d ∧
    result.weeks * (7*nsPerDay) + result.normalized = n))
  return result

structure Tail (m : Mode) (u : Measure) (a : Civil) (d out : Duration) : Prop where
  valid : out.valid = true
  retained : headMonths out = headMonths d
  step : ∃ size n, Rounding.scale u = some size ∧ Rounding.Difference m d.normalized size n ∧
    Finished a d n u out ∧ out.weeks * (7*nsPerDay) + out.normalized = n

theorem tail_correct (ok : tail m u a d = some e) : Tail m u a d e := by
  obtain ⟨size,scale,ok⟩ := Exact.next ok
  dsimp only at ok
  obtain ⟨v,balanced,ok⟩ := Exact.next ok
  obtain ⟨_,same,ok⟩ := Exact.next ok
  cases ok
  unfold guard at same
  split at same <;> try cases same
  rename_i good
  obtain ⟨valid,recombined⟩ := Bool.and_eq_true_iff.mp good
  have agree := of_decide_eq_true recombined
  exact ⟨valid,agree.1,size,_,scale,(Rounding.signed_iff (Rounding.positive scale)).mp rfl,
    finished balanced,agree.2⟩

def relative (m : Mode) (u : Measure) (a b : Civil) : Option Duration := do
  let d ← Exact.calendar false a b
  if (Rounding.span u).isSome then calendar m u a b else tail m u a d

structure Rounded (m : Mode) (u : Measure) (a b : Civil) (e : Duration) : Prop where
  valid : e.valid = true
  rounding : ∃ x, Exact.Calendar false a b x ∧ (Calendar m u a b e ∨ Tail m u a x e)

theorem rounded (ok : relative m u a b = some e) : Rounded m u a b e := by
  obtain ⟨x,exactDiff,ok⟩ := Exact.next ok
  have diff := Exact.exact_calendar exactDiff
  split at ok
  · have proof := calendar_correct ok
    obtain ⟨_,_,_,_,display⟩ := proof
    exact ⟨display.valid,x,diff,.inl (calendar_correct ok)⟩
  · have proof := tail_correct ok
    exact ⟨proof.valid,x,diff,.inr proof⟩

def compute (m : Mode) (u : Measure) (date : Date) (d : Duration) : Option Duration := do
  guard (d.years ≠ 0)
  let .dateTime day time ← Add.compute (.dateTime date {}) false d | none
  relative m u ⟨date,{}⟩ ⟨day,time⟩

structure Result (m : Mode) (u : Measure) (date : Date) (d e : Duration) : Prop where
  largestYear : d.years ≠ 0
  valid : e.valid = true
  calculation : ∃ day time, Add.Added (.dateTime date {}) false d (.dateTime day time) ∧
    Rounded m u ⟨date,{}⟩ ⟨day,time⟩ e

theorem computed {date} (ok : compute m u date d = some e) : Result m u date d e := by
  obtain ⟨_,years,ok⟩ := Exact.next ok
  obtain ⟨target,reached,ok⟩ := Exact.next ok
  cases target <;> try cases ok
  have result := rounded ok
  unfold guard at years
  split at years <;> try cases years
  exact ⟨by assumption,result.valid,_,_,Add.computed reached,result⟩

end JsProof.Objects.Temporal.RelativeRound
