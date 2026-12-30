import Test262TemporalCalendarInputSyntax

/-!
Resolve the constructor or method and the inherited calendarId getter.
Preserve distinct RangeError and TypeError constructors as new arrays
and instances extend the heap. Exhibit a live realm for each route.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarInput
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open TemporalCalendar (Cell Row Sample)
open TemporalTypes (Fault TypeErrorInfo)
open TemporalFuture (calendarIndex literals)
open Objects.Temporal.CalendarInput (usesISO rejected)

variable {S : Type} {r : Realm} {q : Route} {i j : ObjectId} {w u t : World S}
  {x y : Text} {v : Payload} {strict : Bool} {f : Fault} {env : CalendarId.Host}

structure Intrinsics where
  errors : TypeErrorInfo
  getter : ObjectId

variable {a : Intrinsics}

structure Live (r : Realm) (a : Intrinsics) (q : Route) (w : World S) : Prop where
  fn : TemporalFuture.Live r q.site w
  typeError : TemporalBuiltin.ValueSlot w.heap a.errors.proto "constructor" a.errors.ctor
  distinct : a.errors.ctor ≠ r.rangeCtor
  getter : IntrinsicOwn.HasSlot w.heap (r.prototype q.site.family) (key "calendarId")
    (TemporalGetter.field a.getter)
  callable : r.calls a.getter = true

theorem Live.more (h : Live r a q w) (e : w.extendsHeap t) : Live r a q t :=
  ⟨h.fn.preserved e,TemporalBrand.keeps e h.typeError,h.distinct,
    TemporalBrand.keeps e h.getter,h.callable⟩

theorem Live.caught (h : Live r a q w) (f : Fault) :
    ∃ t, TemporalTypes.Caught r a.errors w t f ∧ w.extendsHeap t := by
  cases f with
  | range => exact h.fn.caught
  | type =>
    have typed : TemporalFuture.Live (TemporalTypes.typed r a.errors) q.site w :=
      ⟨h.fn.owner,h.fn.proto,h.fn.method,h.fn.callable,h.fn.create,h.typeError⟩
    exact typed.caught

structure Context (r : Realm) (a : Intrinsics) (q : Route) (i : ObjectId) (w : World S) : Prop where
  live : Live r a q w
  call : TemporalFuture.Context r q.site i w
  site : TemporalFuture.Checked q.site

theorem Context.more (h : Context r a q i w) (e : w.extendsHeap t) : Context r a q i t :=
  ⟨h.live.more e,h.call.preserved e,h.site⟩

theorem Context.resolved (h : Context r a q i w) (strict : Bool) :
    TemporalFuture.Resolved strict r q.site i w :=
  ⟨h.live.fn.resolved strict,h.live.fn.callable,
    fun m => h.live.fn.lookup (h.call.shared (.inr m)) m⟩

namespace Example
open TemporalInvalid.Example (box)

def realm : Realm :=
  ⟨⟨0,1,2,3,fun _ => 4,5,fun i => [3,5,7,9,10].contains i⟩,6,7⟩

def extra : Intrinsics := ⟨⟨8,9⟩,10⟩

def proto := (box "withCalendar" 5).put (key "calendarId") (TemporalGetter.field 10)

def world (q : Route) : World Unit :=
  ⟨⟨[box q.site.family.name 3,{}, {},TemporalBuiltin.Example.owner 4,proto,{},
     box "constructor" 7,{},box "constructor" 9,{},{}],()⟩,fun _ => none,0⟩

theorem live (q : Route) : Live realm extra q (world q) := by
  refine ⟨⟨⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨TemporalBuiltin.Example.owner 4,rfl,rfl⟩,
    ?_,?_,rfl,⟨box _ _,rfl,Object.own_put _ _ _⟩⟩,
    ⟨box _ _,rfl,Object.own_put _ _ _⟩,by decide,⟨proto,rfl,Object.own_put _ _ _⟩,rfl⟩
  · intro ne
    cases q with
    | ctor => exact False.elim (ne rfl)
    | instanceCall => exact ⟨proto,rfl,rfl⟩
  · cases q <;> rfl

end Example

end JsProof.Test262.TemporalCalendarInput
