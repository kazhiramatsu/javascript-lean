import Test262TemporalCalendarCoercionRead

/-!
Keep the calendar slot across all seven failed callbacks. The last bag returns a string-hint observer, whose reply controls the formatting of the same receiver.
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
variable {p : Program} {s : Show}

structure Finished (strict : Bool) (r : Realm) (p : Program) (v : Payload) (s : Show)
    (slots : TemporalCalendarRender.Slots) (i : ObjectId) (w z : World S) : Prop where
  entry : Entry strict r p.method ⟨v,0⟩ none i [] .observer w z
  converted : CoerceOption.Accepted p.method.plan p.method.bag p.reply
  messages : Sample.observer.trace.map (TemporalStringOption.diagnostic .calendarName) =
    TemporalStringOption.expected .calendarName
  brand : z.internal i = some v
  calendar : slots i = some .gregorian
  option : CalendarRender.option (some p.reply) = some s
  result : display .gregorian s v = some p.expected
  same : TemporalStringOption.Emitted r z (.text p.expected) (.primitive (.text p.expected)) z

def Executed (strict : Bool) (h : CalendarId.Host) (r : Realm) (e : TypeErrorInfo)
    (p : Program) (v : Payload) (s : Show) (c : TemporalCalendarRender.Slots) (w z : World S) :=
  ∃ i t u, TemporalCalendarRender.Created strict h r p.render v c w .gregorian i t ∧
    Walk strict r e p.method ⟨v,0⟩ none i [] negatives t u ∧
    Finished strict r p v s (attach c i .gregorian) i u z ∧ w.extendsHeap z

def Verified (strict : Bool) (p : Program) :=
  ∃ v s, Checked p v s ∧
    ∀ {S : Type} {r e h} (c : TemporalCalendarRender.Slots) {w : World S},
      Intl h → Global r e p.method.site w → r.calls r.ctor = true → Clear r w →
        ∃ z, Executed strict h r e p v s c w z

theorem verified (ok : check p = true) (strict : Bool) : Verified strict p := by
  obtain ⟨v,s,proof⟩ := checked ok
  refine ⟨v,s,proof,?_⟩
  intro S r e h c w intl g ctor clear
  have live : TemporalJsonRender.Live r p.render.plan.method p.family w :=
    ⟨g.site.first,g.site.second,g.site.method,ctor,g.site.callable⟩
  obtain ⟨i,t,made,wt⟩ := TemporalCalendarRender.create strict intl live proof.render c .gregorian
  have ctx : Bound r t p.method ⟨v,0⟩ none i [] :=
    ⟨⟨made.saved.ready,made.saved.content⟩,proof.render.source.2.2.1,True.intro,.none⟩
  obtain ⟨u,errors,tu⟩ := TemporalStringOption.walk strict (g.preserved wt)
    (clear.preserved wt) ctx proof.option negatives (fun _ h => h)
  have wu := World.append wt tu
  obtain ⟨z,entry,uz⟩ := TemporalStringOption.enter strict (g.preserved wu)
    (clear.preserved wu) (ctx.later tu) .observer
  have slot := (made.saved.keep (World.append tu uz)).content
  exact ⟨z,i,t,u,made,errors,⟨entry,CoerceOption.accepted proof.option,rfl,slot,
    made.tag,proof.choice,proof.render.first,.text proof.exactText⟩,World.append wu uz⟩

end JsProof.Test262.TemporalCalendarCoercion
