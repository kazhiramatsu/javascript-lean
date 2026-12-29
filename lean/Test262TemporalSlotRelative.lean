import Test262TemporalSlotFields
import ObjectTemporalAddResult
import ObjectTemporalCarryCompute
import ObjectTemporalRangeResult

/-!
The relativeTo cases use a real ISO anchor for duration comparison,
whole-second totals and month rounding. Preserve the time of day in
the addition, admit exact binary64 integers only, and check both
bounds before choosing a half-expanded calendar result.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSlot
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open TemporalTypes (Bag Part)
open GeneratorMeta (V key ascii)
open TemporalRound (Held Created)
open TemporalInvalid (Op)


/-- The relative date means midnight in a calendar without an offset. -/
def finish (d : Date) (v : Duration) : Option Rounding.Civil := do
  let x ← Add.compute (.dateTime d {}) false v
  Rounding.civil x

def Reached (d : Date) (v : Duration) (y : Rounding.Civil) :=
  ∃ x, Add.Added (.dateTime d {}) false v x ∧ Rounding.civil x = some y

theorem reached {d v y} (ok : finish d v = some y) : Reached d v y := by
  obtain ⟨x,h,c⟩ := Exact.next ok
  exact ⟨x,Add.computed h,c⟩

inductive Answer where
  | sign (n : Int)
  | flag (yes : Bool)
  | seconds (n : Int)
  | instance (value : Payload)
  deriving Lean.ToExpr, Repr

def order (a b : Duration) (d : Date) : Option Answer := do
  let x ← finish d a
  let y ← finish d b
  return .sign (ISO.Bounds.signum (x.epoch - y.epoch))

def total (a : Duration) (d : Date) : Option Answer := do
  let y ← finish d a
  let delta := y.epoch - d.utc {}
  let n := delta.tdiv nsPerSecond
  guard (decide (n * nsPerSecond = delta ∧ n.natAbs ≤ 2^53))
  return .seconds n

def round (a : Duration) (d : Date) : Option Answer := do
  guard (decide (a.years ≠ 0))
  let y ← finish d a
  let n ← Carry.months .halfExpand 1 ⟨d,{}⟩ y
  let b ← Rounding.display .yearsMonths n
  return .instance (.duration b)

inductive Relative (d : Date) : TemporalInvalid.Op → List Duration → Answer → Prop where
  | compare : Reached d a x → Reached d b y → Relative d .compare [a,b]
      (.sign (ISO.Bounds.signum (x.epoch-y.epoch)))
  | total : Reached d a y → n * nsPerSecond = y.epoch - d.utc {} → n.natAbs ≤ 2^53 →
      Relative d .total [a] (.seconds n)
  | round : a.years ≠ 0 → Reached d a y → Carry.Chosen .halfExpand 1 ⟨d,{}⟩ y n →
      Rounding.Display .yearsMonths n b → Relative d .round [a] (.instance (.duration b))

theorem ordered {a b d r} (ok : order a b d = some r) : Relative d .compare [a,b] r := by
  obtain ⟨x,h,ok⟩ := Exact.next ok
  obtain ⟨y,g,ok⟩ := Exact.next ok
  cases ok
  exact .compare (reached h) (reached g)

theorem totaled {a d r} (ok : total a d = some r) : Relative d .total [a] r := by
  obtain ⟨y,g,ok⟩ := Exact.next ok
  obtain ⟨_,info,ok⟩ := Exact.next ok
  cases ok
  obtain ⟨eq,range⟩ := of_decide_eq_true (GeneratorMeta.guarded info)
  exact .total (reached g) eq range

theorem rounded {a d r} (ok : round a d = some r) : Relative d .round [a] r := by
  obtain ⟨_,someYear,ok⟩ := Exact.next ok
  obtain ⟨y,g,ok⟩ := Exact.next ok
  obtain ⟨n,k,ok⟩ := Exact.next ok
  obtain ⟨b,out,ok⟩ := Exact.next ok
  cases ok
  exact .round (of_decide_eq_true (GeneratorMeta.guarded someYear)) (reached g)
    (Carry.chosen k) (Rounding.displayed out)

end JsProof.Test262.TemporalSlot
