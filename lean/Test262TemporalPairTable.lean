import Test262TemporalPairEval

/-!
The inner arrays are allocated from left to right, before the row and
the outer table. The evidence for each stored row remembers both dates
and the two independently checked computations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalPair
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State names Scope)
open TemporalMatrix (Ready Entry)
open TemporalBoundary (num)
open GeneratorMeta (ascii)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)


open TemporalBoundary.Dense (Build Table build)
open TemporalMatrix (Eval Stable Total Entry)
open TemporalDistance (evaluate)
open TemporalMove (storedDate)

structure Slot where
  row : Row
  left : ObjectId
  right : ObjectId
  first : DateValue
  second : DateValue
  yearsId : ObjectId
  monthsId : ObjectId

def Slot.values (s : Slot) : List V :=
  [.object s.left,.object s.right,.object s.yearsId,.object s.monthsId]

def Slot.bindings (s : Slot) : List (Key × V) :=
  [(key "one",.object s.left),(key "two",.object s.right),
    (key "yearsTest",.object s.yearsId),(key "monthsTest",.object s.monthsId)]

structure Source (r : Host) (c : Context) (s : Slot) (w : World S) (a : Calendars) : Prop where
  first : Shift.Valid c.p.system c.p.kind s.first
  second : Shift.Valid c.p.system c.p.kind s.second
  left : At r.host c.p s.first w a s.left
  right : At r.host c.p s.second w a s.right

def Write (r : Host) (c : Context) (e : Env) (a : Calendars) (S : Type) : Eval Row Slot S :=
  fun q w y t => y.item.row = q ∧
    bound e q.first (.object y.item.left) ∧ bound e q.second (.object y.item.right) ∧
    Source r c y.item w a ∧ ∃ u m,
      Build r.prior w (q.years.values c) y.item.yearsId u ∧
      Build r.prior u (q.months.values c) y.item.monthsId m ∧
      Build r.prior m y.item.values y.id t

structure Stored (r : Host) (c : Context) (a : Calendars) (y : Entry Slot) (w : World S) : Prop where
  table : Table r.prior w y.id y.item.values
  source : Source r c y.item w a
  years : Table r.prior w y.item.yearsId (y.item.row.years.values c)
  months : Table r.prior w y.item.monthsId (y.item.row.months.values c)
  both : Good c y.item.row y.item.first y.item.second

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Sample} {q : Row}
  {strict : Bool} {p : Program}

variable {s : Slot} {y : Entry Slot}

theorem Source.keep (h : Source r c s w a) (ex : Extension w a t b) : Source r c s t b :=
  ⟨h.first,h.second,ex.slots h.left,ex.slots h.right⟩

theorem Stored.keep (h : Stored r c a y w) (ex : Extension w a t b) : Stored r c b y t :=
  ⟨h.table.keep ex.kept,h.source.keep ex,h.years.keep ex.kept,h.months.keep ex.kept,h.both⟩

theorem stored : Stable (S := S) (Stored r c a) :=
  fun _ _ _ seen ex => seen.keep (same ex _)

theorem Sample.size (x : Sample) (c : Context) : (x.values c).length ≤ Arrays.maxLength := by
  unfold values
  dsimp only
  split
  · exact (show 3 ≤ Arrays.maxLength by decide)
  · exact (show 5 ≤ Arrays.maxLength by decide)

theorem rows {qs : List Row} (s : State r.prior c st e w a)
    (checks : qs.all (Row.check c st)) : Total (Write r c e a S) (Stored r c a) qs w := by
  intro q mem start before
  have active := s.extend (same before a)
  obtain ⟨v,z,left,right,good⟩ := row (TemporalBoundary.each checks q mem)
  obtain ⟨i,first,va,atI⟩ := active.priorDate left
  obtain ⟨j,second,vb,atJ⟩ := active.priorDate right
  obtain ⟨idY,u,h⟩ := build r.prior start (q.years.size c)
  obtain ⟨idM,m,k⟩ := build r.prior u (q.months.size c)
  let item : Slot := ⟨q,i,j,v,z,idY,idM⟩
  have src : Source r c item start a := ⟨va,vb,atI,atJ⟩
  have size : item.values.length ≤ Arrays.maxLength := (show 4 ≤ Arrays.maxLength by decide)
  obtain ⟨id,t,last⟩ := build r.prior m size
  have ut := World.append k.2.2 last.2.2
  have wt := World.append h.2.2 ut
  exact ⟨⟨item,id⟩,t,⟨rfl,first,second,src,u,m,h,k,last⟩,wt,
    last.2.1,src.keep (same wt _),h.2.1.keep ut,k.2.1.keep last.2.2,good⟩

end JsProof.Test262.TemporalPair
