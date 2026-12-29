import Test262TemporalPairChecks

/-!
Only the extra branch of the loop reads withCalendar, year and
monthCode. Its receiver is a date, a date-time, or a zoned date-time.
The original day getter remains part of the shared date realm.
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


open TemporalBuiltin (ValueSlot)
open TemporalEnd (Field)

structure Full (r : Host) (p : Params) (w : World S) : Prop where
  ready : Ready r p w
  extra : p.kind ≠ .yearMonth → ∃ fn y m,
    ValueSlot w.heap (r.prototype p.kind.family) "withCalendar" fn ∧ r.calls fn = true ∧
    Field r.parent p w "year" y ∧ Field r.parent p w "monthCode" m

variable {S : Type} {r : Host} {c : Context} {st : Store} {e f : Env} {w t u m : World S}
  {a b l : Calendars} {i j id : ObjectId} {v z : DateValue} {x : Sample} {q : Row}
  {strict : Bool} {p : Program}

variable {s : Slot} {target : Object} {unit : Text} {g : Env}
variable {params : Params}

theorem Full.keep (h : Full r params w) (ex : w.extendsHeap t) : Full r params t := by
  refine ⟨h.ready.keep ex,?_⟩
  intro kind
  obtain ⟨fn,y,m,prop,call,yf,mf⟩ := h.extra kind
  exact ⟨fn,y,m,TemporalBrand.keeps ex prop,call,
    ⟨TemporalBrand.keeps ex yf.1,yf.2⟩,TemporalBrand.keeps ex mf.1,mf.2⟩

open TemporalDistance.Example (realm world prototype)

theorem available (p : Params) : Full realm p (world p) :=
  ⟨TemporalMatrix.available p,fun _ =>
    ⟨23,24,25,⟨prototype,rfl,rfl⟩,rfl,⟨⟨prototype,rfl,rfl⟩,rfl⟩,⟨prototype,rfl,rfl⟩,rfl⟩⟩

end JsProof.Test262.TemporalPair
