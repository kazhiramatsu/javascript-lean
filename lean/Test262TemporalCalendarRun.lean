import Test262TemporalCalendarLoop

/-!
For each fixed source every allowed host and any live intrinsic
realm admit the full execution. The host with only ISO 8601 and
a concrete heap witness that these quantifiers are nonvacuous.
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

def Executed (strict : Bool) (env : CalendarId.Host) (r : Realm) (e : TypeErrorInfo)
    (p : Program) (w t : World S) :=
  ∃ i j xs z, Setup r p w i j xs z ∧ Context r e p i z ∧
    (p.pairs = false → Length z j xs.length) ∧
    Walk p.pairs (Body strict r e env p i) j xs.length z 0 xs t ∧ w.extendsHeap t

def Verified (strict : Bool) (p : Program) :=
  Checked p ∧ ∀ (S : Type) (env : CalendarId.Host) (r : Realm)
    (e : TypeErrorInfo) (w : World S), Global r e p.site w → ∃ t, Executed strict env r e p w t

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  have h := checked ok
  refine ⟨h,?_⟩
  intro S env r e w g
  obtain ⟨i,j,xs,z,start,ctx,items,sound,wz⟩ := setup env g h
  have each : TemporalInfinity.Along (Body strict r e env p i) xs z :=
    fun x member u e => body strict (ctx.preserved e) h (sound x member u e)
  obtain ⟨t,steps,zt⟩ := walk p.pairs each items
  exact ⟨t,i,j,xs,z,start,ctx,fun _ => (items.2 _ (World.unchanged _)).1,steps,World.append wz zt⟩

theorem realized (h : Verified strict p) :
    ∃ r e, ∃ w t : World Unit, Global r e p.site w ∧ Executed strict CalendarId.minimal r e p w t := by
  obtain ⟨r,e,w,g⟩ := TemporalTypes.possible p.site
  obtain ⟨_,run⟩ := h.2 Unit CalendarId.minimal _ _ w g
  exact ⟨_,_,_,_,g,run⟩

end JsProof.Test262.TemporalCalendar
