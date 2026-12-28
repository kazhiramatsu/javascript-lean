import Test262TemporalCalendarArgument

/-!
Each throw checks the constructor inherited by its fresh exception.
The calendar read happens in the heap after the leading comparison
operand has been converted. Neither the fixture nor the argument
is reconstructed between two assertions in the same iteration.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 23000
namespace JsProof.Test262.TemporalCalendar
open Objects Objects.Temporal
open TemporalInvalid (Site Realm Fixture Attempt Shared Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

variable {S : Type} {r : Realm} {w u t : World S} {x : V}
  {field : Bool} {f : Fault} {i : ObjectId} {a : Sample} {env : CalendarId.Host}
  {p : Program} {s : Site} {e : TypeErrorInfo} {v : V} {xs : List Cell} {c : Cell}
  {strict : Bool} {step : Attempt} {mode : Fault} {b : Option Fixture}

structure Context (r : Realm) (e : TypeErrorInfo) (p : Program) (i : ObjectId) (w : World S)
    : Prop where
  live : Global r e p.site w
  shared : Shared r w p.site p.binding i

theorem Context.preserved (h : Context r e p i w) (ext : w.extendsHeap t) :
    Context r e p i t := ⟨h.live.preserved ext,h.shared.preserved ext⟩

def Call (strict : Bool) (r : Realm) (e : TypeErrorInfo) (env : CalendarId.Host) (p : Program)
    (i : ObjectId) (x v : V) (step : Attempt) (w t : World S) :=
  TemporalBuiltin.Resolved strict w.heap r.root r.fn p.site.target ∧ r.calls r.fn = true ∧
    ∃ z, Entry r p.site w i v step z ∧ Locate z x p.field v ∧
      Failure env z p.field x p.fault ∧ TemporalTypes.Caught r e z t p.fault

def Body (strict : Bool) (r : Realm) (e : TypeErrorInfo) (env : CalendarId.Host) (p : Program)
    (i : ObjectId) (c : Cell) (w t : World S) :=
  Readable w c ∧ ∃ v z, Given r w c.value p.fields v z ∧
    TemporalInfinity.Sequence (Call strict r e env p i c.value v) p.attempts z t

theorem body (strict : Bool) (h : Context r e p i w) (ok : Checked p)
    (data : Sound env p.field p.fault w c) :
    ∃ t, Body strict r e env p i c w t ∧ w.extendsHeap t := by
  obtain ⟨v,z,material,wz,locate⟩ := given r w c.value p.fields
  have each : TemporalInfinity.Along (Call strict r e env p i c.value v) p.attempts z := by
    intro step mem u zu
    have wu := World.append wz zu
    have ctx := h.preserved wu
    obtain ⟨a,entered,ua⟩ := enter ctx.live.site ctx.shared (ok.admitted _ mem) v
    obtain ⟨t,caught,at'⟩ := TemporalTypes.caught (ctx.live.preserved ua) p.fault
    exact ⟨t,⟨ctx.live.site.resolved strict,ctx.live.site.callable,a,entered,
      locate a (World.append zu ua),data.error.preserved (World.append wu ua),caught⟩,
      World.append ua at'⟩
  obtain ⟨t,seq,zt⟩ := TemporalInfinity.sequenceAt each 0
  exact ⟨t,⟨data.bound,v,z,material,seq⟩,World.append wz zt⟩

end JsProof.Test262.TemporalCalendar
