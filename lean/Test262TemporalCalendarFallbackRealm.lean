import Test262TemporalCalendarFallbackEntry

/-!
GetTemporalCalendarIdentifierWithISODefault reads the calendar of an ordinary
object with no Temporal slots. No preparation of the remaining date or time
fields is reached when the calendar conversion throws.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarFallback
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalInvalid (Live Realm Caught)
open GeneratorMeta (key)
open IntrinsicOwn (Reads)

variable {S : Type} {r : Realm} {w t : World S} {p : Program}

def object (r : Realm) (p : Program) : Object :=
  let base : Object := {prototype := some r.objectProto}
  let data := p.fields.foldl (fun o a => o.put (key a.1) (.fresh a.2.value)) base
  data.put (key "calendar") (.fresh (.primitive (.text p.name)))

structure Created (p : Program) (r : Realm) (w t : World S) (i : ObjectId) : Prop where
  created : t = w.push (object r p) none
  fresh : w.heap.node i = none
  result : t.heap.node i = some (object r p)
  ordinary : t.internal i = none
  read : Reads t.heap i (key "calendar") (.primitive (.text p.name))

theorem create (p : Program) (r : Realm) (w : World S) :
    ∃ i t, Created p r w t i ∧ w.extendsHeap t := by
  obtain ⟨fresh,made,slot,pres⟩ := World.push_state w (object r p) none
  refine ⟨_,_,⟨rfl,fresh,made,slot,?_⟩,pres⟩
  exact IntrinsicOwn.reads (w := true) (e := true) (c := true) made (Object.own_put _ _ _)

structure Attempt (strict : Bool) (env : CalendarId.Host) (p : Program)
    (r : Realm) (w t : World S) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap r.root r.fn p.site.target
  callable : r.calls r.fn = true
  argument : ∃ i u, Created p r w u i ∧ Rejected env p.name ∧ Caught r u t

theorem attempt (strict : Bool) {env : CalendarId.Host} (live : Live r p.site w)
    (bad : Rejected env p.name) : ∃ t, Attempt strict env p r w t ∧ w.extendsHeap t := by
  obtain ⟨i,u,made,pres⟩ := create p r w
  obtain ⟨t,raised,kept⟩ := TemporalInvalid.caught (live.preserved pres)
  exact ⟨t,⟨live.resolved strict,live.callable,i,u,made,bad,raised⟩, World.append pres kept⟩

end JsProof.Test262.TemporalCalendarFallback
