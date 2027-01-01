import FlowTemporalCalendarCursor
import FlowTemporalCalendarSetup

/-!
Quantify over the same ambient calendar hosts, built-in realms and worlds.
The supplied host participates in every calendar-name decision. Even the
minimal mandatory host has a concrete realization.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarComposition
open Objects Objects.Temporal TemporalCalendar
open TemporalInvalid (Site Fixture Attempt Ready)
open TemporalTypes (Fault Part Bag Global TypeErrorInfo)
open GeneratorMeta (V num key)
open Values (Text Datum)
open TemporalWorld (Code Machine Trace seq seq_iff ensure ensure_iff trace_iff)
open Flow (Runs)
variable {S : Type} {sys : Machine S} {w t u z : World S} {r : TemporalInvalid.Realm} {strict field : Bool}
  {i j a : ObjectId} {p : TemporalCalendar.Program} {e : TypeErrorInfo} {env : CalendarId.Host}
  {x v : V} {f : Fault} {c : Cell} {cells : List Cell} {step : Attempt}

def compile (strict : Bool) (env : CalendarId.Host) (r : TemporalInvalid.Realm) (e : TypeErrorInfo)
    (p : TemporalCalendar.Program) : Code S Unit :=
  (prepare r p).bind fun parts =>
    traverse p.pairs (body strict r e env p parts.1) parts.2.1 parts.2.2

def Executes (strict : Bool) (env : CalendarId.Host) (r : TemporalInvalid.Realm) (e : TypeErrorInfo)
    (p : TemporalCalendar.Program) (w t : World S) : Prop := Trace (compile strict env r e p) w () t

theorem executes_iff : Executes strict env r e p w t ↔
    ∃ i j xs z, Setup r p w i j xs z ∧ (p.pairs = false → Length z j xs.length) ∧
      Walk p.pairs (Body strict r e env p i) j xs.length z 0 xs t := by
  have row : ∀ i, TemporalTables.Implements (S := S) (body strict r e env p i)
      (Body strict r e env p i) := fun _ {_ _ _ _} => body_iff
  rw [Executes,trace_iff,compile,Runs.bind_iff]
  constructor
  · rintro ⟨⟨i,j,xs⟩,_,made,run⟩
    exact ⟨i,j,xs,_,prepare_iff.mp made,(traverse_iff (row i)).mp run⟩
  · rintro ⟨i,j,xs,_,made,run⟩
    exact ⟨(i,j,xs),_,prepare_iff.mpr made,(traverse_iff (row i)).mpr run⟩

theorem preserves (ok : Executes strict env r e p w t) : w.extendsHeap t := by
  obtain ⟨_,_,_,_,made,_,done⟩ := executes_iff.mp ok
  exact World.append (prepare_preserves made) (walk_preserves body_preserves done)

theorem unique (one : Executes strict env r e p w t) (two : Executes strict env r e p w u) : t = u :=
  (TemporalWorld.unique one two).2

theorem execution_iff (ok : Checked p) (live : Global r e p.site w) :
    Executes strict env r e p w t ↔ Executed strict env r e p w t := by
  constructor
  · intro ran
    obtain ⟨_,_,_,_,made,run⟩ := executes_iff.mp ran
    exact ⟨_,_,_,_,made,(context env live ok made).1,run.1,run.2,preserves ran⟩
  · rintro ⟨_,_,_,_,made,_,size,run,_⟩
    exact executes_iff.mpr ⟨_,_,_,_,made,size,run⟩

def File (strict : Bool) (p : TemporalCalendar.Program) : Prop :=
  Checked p ∧ ∀ (S : Type) (env : CalendarId.Host) (r : TemporalInvalid.Realm)
    (e : TypeErrorInfo) (w : World S), Global r e p.site w → ∃ t, Executes strict env r e p w t

theorem file_iff : File strict p ↔ Verified strict p := by
  constructor
  · rintro ⟨ok,run⟩
    refine ⟨ok,fun S host r e w live => ?_⟩
    obtain ⟨_,h⟩ := run S host r e w live
    exact ⟨_,(execution_iff ok live).mp h⟩
  · rintro ⟨ok,run⟩
    refine ⟨ok,fun S host r e w live => ?_⟩
    obtain ⟨_,h⟩ := run S host r e w live
    exact ⟨_,(execution_iff ok live).mpr h⟩

theorem realized (ok : File strict p) :
    ∃ r e, ∃ w t : World Unit, Global r e p.site w ∧ Executes strict CalendarId.minimal r e p w t := by
  obtain ⟨_,_,_,_,live,h⟩ := TemporalCalendar.realized (file_iff.mp ok)
  exact ⟨_,_,_,_,live,(execution_iff ok.1 live).mpr h⟩

def Pass (strict : Bool) (effective : String) : Prop :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧ File strict p

theorem pass_iff {effective : String} : Pass strict effective ↔ TemporalCalendar.Pass strict effective :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => file_iff

theorem pass {src header body : String} {ts : Tokens}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Pass strict (script strict src) :=
  ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,file_iff.mpr (verified ok strict)⟩

end JsProof.Test262.TemporalCalendarComposition
