import ObjectTemporalCivilBalance
import ObjectTemporalCivilRead
import ObjectTemporalCivilBound
import ObjectTemporalDuration

/-!
The date-only part of Temporal.Duration. A plain year-month uses
calendar day one as its reference. A date-time keeps the supplied
12:34 wall clock. The zoned case has a fixed UTC offset.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Civil.Shift
open CalendarYear CalendarMonth Balance

structure Amount where
  years : Int := 0
  months : Int := 0
  weeks : Int := 0
  days : Int := 0
  deriving Repr, DecidableEq, Lean.ToExpr

def Amount.duration (d : Amount) : Duration :=
  {years := d.years, months := d.months, weeks := d.weeks, days := d.days}

def Amount.negated (d : Amount) : Amount :=
  ⟨-d.years,-d.months,-d.weeks,-d.days⟩

def Amount.orient (sub : Bool) (d : Amount) := if sub then d.negated else d

def Amount.elapsed (d : Amount) := 7 * d.weeks + d.days

def Amount.allowed (d : Amount) (k : CalendarYear.Kind) :=
  d.duration.valid && (k != .yearMonth || decide (d.days = 0 ∧ d.weeks = 0))

theorem Amount.inverse (d : Amount) : d.negated.negated = d := by
  cases d
  unfold negated
  simp only [Int.neg_neg]

theorem Amount.directions (d : Amount) (sub : Bool) :
    d.negated.orient sub = d.orient (!sub) := by
  cases sub
  · rfl
  · exact d.inverse

structure Valid (s : System) (k : CalendarYear.Kind) (v : DateValue) : Prop where
  provider : s.plan v.place.year = some v.calendarYear
  projection : Located v.place v.calendarYear k (v.payload k)
  anchor : k = .yearMonth → v.place.day = 1

theorem Valid.read {s k v} (h : Valid s k v) :
    decode s k v.place.year (v.payload k) = some (v.read s k) ∧
    clockNs (v.payload k) = (v.read s k).time.map (fun t => (t.ns : Int)) := by
  refine ⟨?_, localClock k _⟩
  unfold decode
  rw [h.provider]
  change ((dayOf (v.payload k)).bind v.calendarYear.atDay >>= fun t =>
    some ((Place.mk v.place.year t.1 t.2).view s k v.calendarYear)) = _
  rw [h.projection.inverse]
  rfl

theorem opening {s k v f} (ok : createDate s k f = some v) : Valid s k v := by
  have h := (created ok).2
  refine ⟨h.provider,h.projection,?_⟩
  intro ek
  subst k
  have d := h.day
  exact (Option.some.inj d).symm

theorem unpack {u : Option α} {f : α → Option β} {b : β}
    (ok : (u >>= f) = some b) : ∃ a, u = some a ∧ f a = some b := by
  cases u with
  | none => contradiction
  | some a => exact ⟨a,rfl,ok⟩

theorem requireTrue {u : Unit} {b : Bool} (ok : (guard b : Option Unit) = some u) :
    b = true := by
  cases b
  · contradiction
  · rfl

end JsProof.Objects.Temporal.Civil.Shift
