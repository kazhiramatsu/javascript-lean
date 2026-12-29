import Test262TemporalCalendar
import Test262TemporalRoundObject
import ObjectDefineOwn

/-!
The helper defines two distinct throwing getters on an initialized
Temporal object. Fuse the definitions into its fresh allocation before
it escapes to the callback. Either public lookup invokes the corresponding
getter. The slot lookup is independent of the getter implementation.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalSlot
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open TemporalRound (Point)
open TemporalInvalid (Realm Site Live)
open TemporalOptions (Clean fieldKey)
open Objects.Temporal.Options (Measure Field)
open Objects.Temporal.Rounding (Mode)
open TemporalTypes (Bag Part)
open GeneratorMeta (V key ascii)
open TemporalRound (Held Created)
open TemporalInvalid (Op)

variable {S : Type} {r : Realm} {w u v t z : World S} {a b g h i j : ObjectId}
  {s : Site} {x : Payload} {strict : Bool}

def iso : Text := ascii "iso8601"

def calendar : Payload → Option Text
  | .date _ | .dateTime .. | .yearMonth _ | .monthDay _ | .zonedUTC _ => some iso
  | _ => none

/-- Only the already initialized slot branch. Falling back to a
property or converting another value is not part of this transition. -/
def lookup (w : World S) (i : ObjectId) := (w.internal i).bind calendar

def poisoned (proto g h : ObjectId) : Object :=
  let o : Object := { prototype := some proto }
  let o := o.put (key "calendar") (.accessor (some g) none false false)
  o.put (key "calendarId") (.accessor (some h) none false false)

structure Definitions (proto g h : ObjectId) : Prop where
  installed : ∃ middle, Properties.Applied {prototype := some proto}
      (key "calendar") {getter := some (some g)} middle ∧
    Properties.Applied middle (key "calendarId") {getter := some (some h)} (poisoned proto g h)
  reader : (poisoned proto g h).own (key "calendar") =
    some (.accessor (some g) none false false)
  identity : (poisoned proto g h).own (key "calendarId") =
    some (.accessor (some h) none false false)
  parent : (poisoned proto g h).prototype = some proto

theorem definitions (proto g h : ObjectId) : Definitions proto g h := by
  refine ⟨⟨_,Properties.define_iff.mp rfl,Properties.define_iff.mp ?_⟩,?_,?_,?_⟩ <;> rfl

structure Tagged (r : Realm) (w : World S) (x : Payload) (i g h : ObjectId) : Prop where
  node : w.heap.node i = some (poisoned (r.prototype x.family) g h)
  slot : w.internal i = some x
  resolved : calendar x = some iso
  separate : g ≠ h

theorem Tagged.more (p : Tagged r w x i g h) (e : w.extendsHeap u) : Tagged r u x i g h :=
  ⟨(e.2 _ _ p.node).1,(e.2 _ _ p.node).2.trans p.slot,p.resolved,p.separate⟩

structure Guarded (w : World S) (i g h : ObjectId) : Prop where
  slot : lookup w i = some iso
  calendar : ∀ call, Get call w.heap i (key "calendar") (.object i) 2
    (call g (.object i) [] w.heap)
  identity : ∀ call, Get call w.heap i (key "calendarId") (.object i) 2
    (call h (.object i) [] w.heap)

theorem Tagged.distinguish (p : Tagged r w x i g h) : Guarded w i g h := by
  have d := definitions (r.prototype x.family) g h
  refine ⟨?_,fun _ => ⟨_,Search.own p.node d.reader,Objects.Read.getter⟩,
    fun _ => ⟨_,Search.own p.node d.identity,Objects.Read.getter⟩⟩
  rw [lookup,p.slot]
  exact p.resolved

def create (r : Realm) (x : Payload) (w : World S) : World S :=
  let a := w.push {} none
  let b := a.push {} none
  b.push (poisoned (r.prototype x.family) w.heap.nodes.length a.heap.nodes.length) (some x)

theorem fresh (r : Realm) (w : World S) (ok : calendar x = some iso) :
    let a := w.push {} none
    let b := a.push {} none
    Tagged r (create r x w) x b.heap.nodes.length w.heap.nodes.length a.heap.nodes.length ∧
      w.extendsHeap (create r x w) := by
  let a := w.push {} none
  let b := a.push {} none
  let o := poisoned (r.prototype x.family) w.heap.nodes.length a.heap.nodes.length
  obtain ⟨_,node,slot,ext⟩ := World.push_state b o (some x)
  have earlier := World.push_state w {} none
  exact ⟨⟨node,slot,ok,Nat.ne_of_lt (Heap.node_lt earlier.2.1)⟩,
    World.append earlier.2.2.2 (World.append (World.push_preserves a {} none) ext)⟩

end JsProof.Test262.TemporalSlot
