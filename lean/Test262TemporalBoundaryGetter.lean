import Test262TemporalBoundaryArgument
import Test262TemporalEnd

/-!
Day and month length are read through the prototype on their actual
receivers. In both cases, recover the number from the stored ISO day.
The comparison refers to the length of the destination month.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalBoundary
open Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params)
open Civil.Shift (Amount)


open Objects
open GeneratorMeta (key str V)
open TemporalMerge (Calendars At OptionAt Prepared origin prepare put)
open TemporalDay (Extension same grow)
open TemporalBuiltin (ValueSlot PrototypeSlot)

open TemporalEnd (GetNumber getter widthFrom dayFrom)
open CountedLoop (value)

structure ReadDay (r : Host) (p : Params) (i : ObjectId) (v : DateValue)
    (w : World S) : Prop where
  get : GetNumber w i p "day" r.day v.place.day
  actual : ∃ x, w.internal i = some x ∧ dayFrom p v.place.year x = some v.place.day

structure AssertMinimum (r : Host) (p : Params) (i j : ObjectId) (v z : DateValue)
    (w : World S) : Prop where
  left : ReadDay r p j z w
  right : ReadDay r p i v w
  length : ∃ n x, GetNumber w j p "daysInMonth" r.count n ∧
    w.internal j = some x ∧ widthFrom p.system z.place.year x = some n ∧
    TemporalYear.Same (value z.place.day) (value (min v.place.day n))

variable {S : Type} {w t u : World S} {r : Host} {p : Params}
  {c b a : Calendars} {i j id : ObjectId} {v z out : DateValue} {d : Amount}
  {sub back : Bool}

theorem readDay (date : p.kind ≠ .yearMonth) (live : Live r p w)
    (slot : At r.host p v w c i) (good : Valid p v) : ReadDay r p i v w := by
  refine ⟨getter slot live.fields.day _,_,slot.slot,?_⟩
  unfold dayFrom
  rw [good.read.1]
  change (if p.kind = .yearMonth then none else some v.place.day) = _
  rw [ite_eq_right date]

theorem assertMinimum (date : p.kind ≠ .yearMonth) (live : Live r p w)
    (left : At r.host p z w c j) (right : At r.host p v w c i)
    (src : Valid p v) (dst : Valid p z) (test : Minimum v z) :
    AssertMinimum r p i j v z w := by
  obtain ⟨n,size,equal⟩ := test.matchesDay
  refine ⟨readDay date live left dst,readDay date live right src,n,_,
    getter left live.fields.count _,left.slot,?_,?_⟩
  · unfold widthFrom
    rw [dst.provider]
    change ((CalendarYear.dayOf (z.payload p.kind)).bind z.calendarYear.atDay >>=
      fun pos => CalendarMonth.width z.calendarYear.widths (pos.1-1)) = some n
    rw [dst.projection.inverse]
    exact size
  · rw [← equal]
    exact TemporalYear.same (.num _)

structure Compare (r : Host) (p : Params) (w : World S) (c : Calendars)
    (i j : ObjectId) (v z : DateValue) : Prop where
  actual : At r.host p z w c j
  target : At r.host p v w c i
  supplied : ∃ x, w.internal i = some x ∧
    decode p.system p.kind v.place.year x = some (expected p v).view ∧
    clockNs x = (expected p v).view.time.map (fun t => (t.ns : Int))
  checked : TemporalMerge.Observed (expected p v) p z

theorem compared (actual : At r.host p z w c j) (target : At r.host p v w c i)
    (valid : Valid p v) (test : TemporalMerge.Observed (expected p v) p z) :
    Compare r p w c i j v z :=
  ⟨actual,target,⟨_,target.slot,valid.read⟩,test⟩

end JsProof.Test262.TemporalBoundary
