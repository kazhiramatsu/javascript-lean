import Test262TemporalMatrixUnits

/-!
Resolve both date references before constructing any unit array in
the row. Keep the original object identities in the stored values.
The inner loop can subsequently reuse these bindings without evaluating
the date expressions again.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1900000
set_option maxRecDepth 26000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMatrix
open Objects Objects.Temporal Objects.Temporal.Civil
open TemporalMerge (Params Calendars At)
open TemporalBoundary (Span)
open TemporalDay (Extension same grow Initialized)
open GeneratorMeta (key V str)
open Civil.Shift (Amount)
open Values (Text)

open TemporalMove (Context Statement Store State storedDate Scope)
open TemporalDistance (Host Live Call)
open TopLevel (Env)
open TemporalDay (bound Pending)
open TemporalBoundary (Start)

structure Source (r : Host) (c : Context) (x : Slot) (w : World S) (a : Calendars) : Prop where
  first : Shift.Valid c.p.system c.p.kind x.first
  second : Shift.Valid c.p.system c.p.kind x.second
  left : At r.host c.p x.first w a x.left
  right : At r.host c.p x.second w a x.right

def WriteRow (r : Host) (c : Context) (e : Env) (a : Calendars) (S : Type) : Eval Row Slot S :=
  fun q w y t => y.item.row = q ∧
    bound e q.first (.object y.item.left) ∧ bound e q.second (.object y.item.right) ∧
    Source r c y.item w a ∧ ∃ m, Make (WriteCase r c S) q.units w y.item.units m ∧
      TemporalBoundary.Dense.Build r.prior m y.item.cells y.id t

structure Stored (r : Host) (c : Context) (a : Calendars) (y : Entry Slot) (w : World S) : Prop where
  table : TemporalBoundary.Dense.Table r.prior w y.id y.item.cells
  source : Source r c y.item w a
  parts : ∀ x ∈ y.item.units, Held r c y.item.first y.item.second x w

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Case} {q : Row}
  {strict : Bool} {p : Program}

theorem Source.keep {s : Slot} (h : Source r c s w a) (ex : Extension w a t b) :
    Source r c s t b :=
  ⟨h.first,h.second,ex.slots h.left,ex.slots h.right⟩

theorem Stored.keep {y : Entry Slot} (h : Stored r c a y w) (ex : Extension w a t b) :
    Stored r c b y t :=
  ⟨h.table.keep ex.kept,h.source.keep ex,
    fun x mem => held x _ _ (h.parts x mem) ex.kept⟩

theorem stored : Stable (S := S) (Stored r c a) :=
  fun _ _ _ seen ex => seen.keep (same ex _)

theorem rows {qs : List Row} (s : State r.prior c st e w a)
    (checks : qs.all (Row.check c st)) :
    Total (WriteRow r c e a S) (Stored r c a) qs w := by
  intro q mem start before
  have active := s.extend (same before a)
  obtain ⟨fits,v,z,left,right,good⟩ := row (TemporalBoundary.each checks q mem)
  obtain ⟨i,first,va,atI⟩ := active.priorDate left
  obtain ⟨j,second,vb,atJ⟩ := active.priorDate right
  obtain ⟨xs,m,trace,wm,len,live⟩ := make held (units r start good)
  let slot : Slot := ⟨q,i,j,v,z,xs⟩
  have source : Source r c slot start a := ⟨va,vb,atI,atJ⟩
  have size : slot.cells.length ≤ Arrays.maxLength := by
    rw [Slot.cells,List.length_append,List.length_map]
    change 3 + xs.length ≤ _
    rw [len];exact fits
  obtain ⟨id,t,built⟩ := TemporalBoundary.Dense.build r.prior m size
  have wt := World.append wm built.2.2
  exact ⟨⟨slot,id⟩,t,⟨rfl,first,second,source,m,trace,built⟩,wt,
    built.2.1,source.keep (same wt _),fun x hx => held x _ _ (live x hx) built.2.2⟩

end JsProof.Test262.TemporalMatrix
