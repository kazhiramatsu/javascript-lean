import Test262TemporalAliasBinding

/-!
The two script modes run the same intrinsic rules with different
binding goals. Track freshness, reads and writes to the projected
binding environment and the identity of the receiver after every call.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000
namespace JsProof.Test262.TemporalAlias
open Objects Objects.Temporal Objects.Temporal.Alias
open Values (Text)

variable {S : Type} {r : Realm} {p : Program} {w t : Snapshot S}
  {x : Cell} {i : ObjectId} {expected : Text}

def calendarAt (state : Snapshot S) (j : ObjectId) : Option Text :=
  (state.ids j).map fun id => Alias.ascii id.name

structure ReadID (proto : Prototypes) (s : Snapshot S) (j : ObjectId) (cell : Cell) (id : Text)
    : Prop where
  held : Holds proto s j cell
  getter : CalendarResult cell id
  read : calendarAt s j = some id

theorem readID {proto : Prototypes} (h : Holds proto w i x) (ok : CalendarResult x expected) :
    ReadID proto w i x expected := by
  refine ⟨h,ok,?_⟩
  rw [calendarAt,h.id,ok.value]
  rfl

inductive Runs (strict : Bool) (r : Realm) (g : Object) (w : Snapshot S) :
    Program → Snapshot S → Prop where
  | direct {a b x y id next i j u t}
      (first : Constructed a x) (start : Created r.prototype w x i u)
      (read : ReadID r.prototype u i x id)
      (second : Constructed b y) (finish : Created r.prototype u y j t)
      (bindings : ResultBindings strict g i j) (fresh : i ≠ j)
      (prior : Holds r.prototype t i x)
      (again : ReadID r.prototype t j y next) : Runs strict r g w (.direct a id b next) t
  | replace {q arg id x c i j u t}
      (initial : Constructed q x) (start : Created r.prototype w x i u)
      (binding : Receiver strict g i)
      (registered : (method q.family true "withCalendar").Listed)
      (key : Alias.Resolved CalendarId.all arg c)
      (finish : Created r.prototype u {x with calendar := c} j t)
      (fresh : i ≠ j) (prior : Holds r.prototype t i x)
      (read : ReadID r.prototype t j {x with calendar := c} id) :
      Runs strict r g w (.replace q arg id) t
  | fromBoth {a f x id t} (registered : (method f false "from").Listed)
      (sameResults : Shared a f x) (visits : Visit r a x w t)
      (getter : CalendarResult x id)
      (read : ∀ (u : Snapshot S) k, Holds r.prototype u k x → ReadID r.prototype u k x id) :
      Runs strict r g w (.fromBoth a f id) t
  | compareBoth {q a op x i u t} (initial : Constructed q x)
      (start : Created r.prototype w x i u) (binding : Receiver strict g i)
      (registered : (method q.family true op.name).Listed)
      (sameResults : Shared a q.family x) (calls : Compared r i x op a u t) :
      Runs strict r g w (.compareBoth q a op) t

theorem fresh {u : Snapshot S} {y : Cell} {j : ObjectId} {proto : Prototypes}
    (a : Created proto w x i u) (b : Created proto u y j t) : i ≠ j := by
  intro eq
  have h := b.iso.2.1
  rw [← eq,a.node] at h
  contradiction

end JsProof.Test262.TemporalAlias
