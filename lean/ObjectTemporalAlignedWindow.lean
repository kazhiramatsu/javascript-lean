import ObjectTemporalCarryCompute

/-!
For exact ISO differences the lower bound retains all larger
calendar fields even when the rounded unit is zero. The next bound
is computed independently from the origin, in the same direction.
Both must be representable before a rounding decision is admitted.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Aligned
open Values (Number Text)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode Civil orient direction)
open Precision (Settings Fields)
open Carry (Params Config)
open Rounding (gap suitable Shift)

def unitCount (u : Measure) (d : Duration) : Int :=
  match u with
  | .year => d.years
  | .month => d.months
  | .week => d.weeks
  | _ => 0

def singleton (u : Measure) (q : Int) : Duration :=
  match u with
  | .year => { years := q }
  | .month => { months := q }
  | .week => { weeks := q }
  | _ => {}

/-- Day nudges use calendar windows only in zoned computations. -/
def allowed (f : Family) : Measure → Measure → Bool
  | .year,.month => true
  | .month,.week => true
  | .year,.day | .month,.day | .week,.day => decide (f = .zonedDateTime)
  | _,_ => false

def offset (large : Measure) (q : Int) (small : Measure) (k : Int) :=
  let d := singleton large q
  let months := 12 * d.years + d.months + (if small = .month then k else 0)
  let days := 7 * d.weeks + (if small = .week then 7*k else if small = .day then k else 0)
  (months,days)

def boundary (x : Civil) (p : Int × Int) : Option Int := do
  guard (suitable x 1 p.1)
  let time := (x.shift 1 p.1).epoch + p.2*nsPerDay
  guard (validInstant time)
  return time

structure Boundary (x : Civil) (p : Int × Int) (time : Int) : Prop where
  addMonths : Shift x 1 p.1 (x.shift 1 p.1)
  addDays : time = (x.shift 1 p.1).epoch + p.2*nsPerDay
  valid : validInstant time = true

theorem atBoundary {x p t} (h : boundary x p = some t) : Boundary x p t := by
  unfold boundary at h
  obtain ⟨_,a,h⟩ := Exact.next h
  obtain ⟨_,b,h⟩ := Exact.next h
  cases h
  exact ⟨Rounding.suitable_shift (Resolution.guard_true a),rfl,Resolution.guard_true b⟩

def nextUnit (q : Int) (k : Nat) := orient (decide (q < 0)) k

def interval (x y : Civil) (large small : Measure) (q : Int) (k : Nat) : Option Int := do
  let s ← boundary x (offset large q small 0)
  let e ← boundary x (offset large q small (nextUnit q k))
  let back := decide (q < 0)
  guard (decide (x.date.day ≤ 28 ∧ 0 < gap back x y ∧ s = y.epoch ∧
    0 < orient back (e-s)))
  return e

structure Interval (x y : Civil) (large small : Measure) (q : Int) (k : Nat)
    (finish : Int) : Prop where
  unclipped : x.date.day ≤ 28
  nonempty : 0 < gap (decide (q < 0)) x y
  start : Boundary x (offset large q small 0) y.epoch
  stop : Boundary x (offset large q small (nextUnit q k)) finish
  width : 0 < orient (decide (q < 0)) (finish-y.epoch)
  exactMode : ∀ mode : Mode, (mode.unsigned (decide (q < 0))).choose 0 (y.epoch-y.epoch)
    (orient (decide (q < 0)) (finish-y.epoch)) = 0

theorem endpoint {x y large small q k e} (ok : interval x y large small q k = some e) :
    Interval x y large small q k e := by
  unfold interval at ok
  obtain ⟨s,h,ok⟩ := Exact.next ok
  obtain ⟨t,g,ok⟩ := Exact.next ok
  obtain ⟨_,v,ok⟩ := Exact.next ok
  obtain ⟨valid,nonempty,eq,width⟩ := of_decide_eq_true (Resolution.guard_true v)
  cases ok
  subst s
  refine ⟨valid,nonempty,atBoundary h,atBoundary g,width,?_⟩
  intro mode
  rw [Int.sub_self]
  exact Carry.choice_exact _ _ _ _

end JsProof.Objects.Temporal.Aligned
