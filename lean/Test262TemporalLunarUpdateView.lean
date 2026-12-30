import Test262TemporalLunarUpdateRead

/-!
Read back the stored ISO day, the calendar fields and the clock separately.
At UTC midnight the zoned and plain projections agree even for negative
epoch days. A null year-month reference requires a second date conversion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarUpdate
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params)
open TemporalLunarDelta (payload allowed dateFields bag allRead readAll build Built)
open TemporalDistance (Host)
open GeneratorMeta (ascii)
open Objects.Intl

def read (p : Params) (v : DateValue) : View :=
  {v.read p.system p.kind with time := midnight p.kind}

def decodeAt (p : Params) (y : Int) (v : Payload) : Option View :=
  (decode p.system p.kind y v).map fun r => {r with time := midnight p.kind}

def projected (p : Params) (v : DateValue) := payload (TemporalMerge.plain p.kind) v

structure Reading (p : Params) (v : DateValue) (value : Payload) (expected : View) : Prop where
  fields : decodeAt p v.place.year value = some expected
  time : clockNs value = expected.time.map (fun t => (↑t.ns : Int))

variable {p : Params} {v : DateValue} {f : Civil.Fields}

theorem day (k : CalendarYear.Kind) (v : DateValue) :
    CalendarYear.dayOf (payload k v) = some (v.place.date v.calendarYear).epochDays := by
  cases k with
  | zoned =>
    let d := v.place.date v.calendarYear
    change some ((d.epochDays*nsPerDay + 0)/nsPerDay) = _
    rw [Int.add_zero,Int.mul_ediv_cancel _ (by decide)]
  | _ => rfl

theorem time (k : CalendarYear.Kind) (v : DateValue) :
    clockNs (payload k v) = (midnight k).map (fun t => (↑t.ns : Int)) := by
  cases k with
  | zoned =>
    let d := v.place.date v.calendarYear
    change some ((d.epochDays*nsPerDay + 0)%nsPerDay) = some 0
    rw [Int.add_zero,Int.mul_emod_left]
  | _ => rfl

theorem reads (stored : Resolved f p.system p.kind v) (k : CalendarYear.Kind)
    (same : midnight k = midnight p.kind) : Reading p v (payload k v) (read p v) := by
  have eq := stored.read.1
  have old : CalendarYear.dayOf (v.payload p.kind) =
      some (v.place.date v.calendarYear).epochDays := CalendarYear.local_day p.kind _
  refine ⟨?_,?_⟩
  · unfold decodeAt
    unfold decode at eq ⊢
    rw [day,← old,eq]
    rfl
  · rw [time,same]; rfl

def agrees (p : Params) (v : DateValue) (expected : View) :=
  decide (read p v = expected) && TemporalMerge.reference v p (p.kind == .yearMonth) &&
    (projected p v).valid

structure Observed (p : Params) (v : DateValue) (expected : View) : Prop where
  type : (projected p v).family = (TemporalMerge.plain p.kind).family
  valid : (projected p v).valid
  output : Reading p v (projected p v) expected
  original : Reading p v (payload p.kind v) expected
  reference : TemporalMerge.ReferenceDay v p (p.kind == .yearMonth)

theorem observed {expected : View} (stored : Resolved f p.system p.kind v)
    (h : agrees p v expected) : Observed p v expected := by
  rw [agrees,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨TemporalLunarDelta.family _ _,h.2,?_,?_,TemporalMerge.reference_day h.1.2⟩
  · rw [← h.1.1]
    apply reads stored
    cases p.kind <;> rfl
  · rw [← h.1.1]
    exact reads stored _ rfl

end JsProof.Test262.TemporalLunarUpdate
