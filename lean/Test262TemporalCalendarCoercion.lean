import Test262TemporalCalendarCoercionRun

/-!
Connect the helper call to the source in each Script mode. Require Gregorian availability and also construct a concrete host, heap and complete execution.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarCoercion
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.CoerceOption (Sample negatives)
open Objects.Temporal.CalendarRender (Name Show Intl display)
open TemporalTypes (Global TypeErrorInfo)
open TemporalInvalid (Realm Site)
open TemporalRound (Point)
open TemporalCalendarRender (attach)
open TemporalStringOption (Clear Walk Bound Entry)
open Objects.Temporal.Options (ascii)
variable {S : Type} {r : Realm} {e : TypeErrorInfo} {h : CalendarId.Host}
  {w t z : World S} {i : ObjectId} {c : TemporalCalendarRender.Slots} {v : Payload} {strict : Bool}
variable {p : Program}

def Realized (strict : Bool) (p : Program) :=
  ∃ r e v s, ∃ w z : World Unit, Global r e p.method.site w ∧ Clear r w ∧
    r.calls r.ctor = true ∧ Checked p v s ∧
    Executed strict CalendarId.all r e p v s (fun _ => none) w z

open TemporalInvalid.Example in
theorem realized (valid : Verified strict p) : Realized strict p := by
  obtain ⟨v,s,proof,execute⟩ := valid
  let site := p.method.site
  obtain ⟨_,node,_,first⟩ := World.push_state (world site) (box "constructor" 9) none
  let start := (world site).push (box "constructor" 9) none
  obtain ⟨_,_,_,next⟩ := World.push_state start {} none
  have g : Global realm ⟨8,9⟩ site (start.push {} none) :=
    ⟨(live site).preserved (World.append first next),
      ⟨_,(next.2 _ _ node).1,Object.own_put _ _ _⟩,by decide⟩
  have clean : Clear realm (world site) :=
    ⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨{},rfl,rfl,fun _ => rfl⟩⟩
  have ready := clean.preserved (World.append first next)
  obtain ⟨t,run⟩ := execute (fun _ => none) CalendarRender.available g rfl ready
  exact ⟨_,_,v,s,_,t,g,ready,rfl,proof,run⟩

def Certified (strict : Bool) (effective : String) :=
  ∃ ts p, LexedWith lexAll strict effective ts ∧ parse ts = some p ∧
    Verified strict p ∧ Realized strict p

theorem prove {src header body : String} {ts : Tokens} {p : Program}
    (bind : src = header ++ body) (comment : headerOK header = true)
    (tokens : lexAll body = .ok ts) (parsed : parse ts = some p)
    (ok : check p = true) (strict : Bool) : Certified strict (script strict src) := by
  have v := verified ok strict
  exact ⟨ts,p,lexedWith _ bind comment tokens strict,parsed,v,realized v⟩

end JsProof.Test262.TemporalCalendarCoercion
