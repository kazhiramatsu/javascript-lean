import Test262TemporalCalendarChangeRealm

/-!
Keep the precise argument list during method entry. A successful ISO
calendar update allocates a new object with the same payload. Read the
calendar on that object through its actual prototype accessor.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarChange
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready)
open TemporalTypes (TypeErrorInfo)
open TemporalPartial (Home)
open Objects.Temporal.CalendarChange (Decision Resolve receives carries convert)
open TemporalRelations (Definition Source)
variable {S : Type} {base w t u v : World S} {r : Realm} {f g : Family} {e : TypeErrorInfo}
  {i j a : ObjectId} {strict : Bool}

def Resolved (w : World S) (args : List V) (d : Decision) :=
  ∀ resolve : Resolve, resolve ISO.isoId = .found ISO.isoId →
    convert resolve (TemporalSlot.lookup w) args = d

theorem branded {x : Payload} (slot : w.internal j = some x)
    (ok : carries x.family = true) : Resolved w [.object j] (.found ISO.isoId) := by
  have cal : TemporalSlot.calendar x = some ISO.isoId := by
    cases x <;> first | rfl | cases ok
  intro resolve _
  apply CalendarChange.readsSlot
  rw [TemporalSlot.lookup,slot]
  exact cal

structure Copy (strict : Bool) (r : Realm) (f : Family) (w : World S) (i : ObjectId)
    (args : List V) (j : ObjectId) (t : World S) : Prop where
  invoke : Dispatch strict r f w i args
  calendar : Resolved w args (.found ISO.isoId)
  preserve : ∃ x, w.internal i = some x ∧ x.family = f ∧ w.create r.prototype x = some (j,t) ∧
    w.Created r.prototype x j t ∧ t.internal j = w.internal i
  fresh : i ≠ j
  registered : "calendarId" ∈ TemporalAPI.getters f.name
  property : ∃ id, r.calls id = true ∧ TemporalSlot.lookup t j = some ISO.isoId ∧
    ∀ call, Get call t.heap j (key "calendarId") (.object j) 2 (call id (.object j) [] t.heap)
  frame : w.extendsHeap t

theorem copy (strict : Bool) (h : Live r e f w) (obj : Ready r w f i) (ok : receives f = true)
    {args : List V} (argsOK : Resolved w args (.found ISO.isoId)) :
    ∃ j t, Copy strict r f w i args j t := by
  have fn := dispatch strict h obj args ok
  obtain ⟨x,slot,tag,valid,receiver⟩ := obj
  obtain ⟨j,t,hit,made⟩ := World.created w r.prototype valid
  have saved := made
  obtain ⟨_,absent,node,assign,_,_,ext⟩ := made
  obtain ⟨id,field,get⟩ := (h.more ext).getter
  have data : TemporalSlot.calendar x = some ISO.isoId := by
    rw [← tag] at ok
    cases x <;> first | rfl | cases ok
  rw [tag] at node
  obtain ⟨o,base,own⟩ := field
  refine ⟨_,_,fn,argsOK,⟨x,slot,tag,hit,saved,assign.trans slot.symm⟩,?_,?_,
    ⟨id,get,?_,fun _ => ⟨_,Search.parent node rfl rfl (.own base own),Objects.Read.getter⟩⟩,ext⟩
  · intro same
    subst j
    rw [absent] at receiver
    cases receiver
  · apply TemporalGetter.member
    cases f <;> first | rfl | cases ok
  · rw [TemporalSlot.lookup,assign]
    exact data

structure Refused (strict : Bool) (r : Realm) (e : TypeErrorInfo) (f : Family)
    (i : ObjectId) (args : List V) (w t : World S) : Prop where
  invoke : Dispatch strict r f w i args
  bad : Resolved w args .typeError
  caught : TemporalTypes.Caught r e w t .type
  frame : w.extendsHeap t

theorem refused (strict : Bool) (h : Live r e f w) (obj : Ready r w f i) (ok : receives f = true)
    {args : List V} (bad : Resolved w args .typeError) :
    ∃ t, Refused strict r e f i args w t := by
  obtain ⟨t,catching,ext⟩ := TemporalTypes.caught h.host.global .type
  exact ⟨t,dispatch strict h obj args ok,bad,catching,ext⟩

end JsProof.Test262.TemporalCalendarChange
