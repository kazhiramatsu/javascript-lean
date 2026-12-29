import Test262TemporalMergeBag

/-!
The calling realm supplies distinct exception constructors. Preserve
the intrinsic path and the calendar slot independently of the ISO
payload. In particular an ISO date can denote different years in two
different calendars.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxHeartbeats 1400000
set_option maxRecDepth 22000
namespace JsProof.Test262.TemporalMerge
open Objects.Temporal Objects.Temporal.Civil

open Objects
open GeneratorMeta (key)
open TemporalBuiltin (ValueSlot)

def Program.site (p : Program) : TemporalInvalid.Site := ⟨p.kind.family,.withFields⟩

def Program.factory (p : Program) : TemporalBuiltin.Target :=
  .method p.kind.family.name false "from"

structure Realm extends base : TemporalInvalid.Realm where
  typeError : TemporalTypes.TypeErrorInfo
  factory : ObjectId

structure Live (r : Realm) (p : Program) (w : World S) : Prop where
  clean : TemporalTypes.Clean r.base w
  global : TemporalTypes.Global r.base r.typeError p.site w
  method : ValueSlot w.heap r.ctor "from" r.factory
  callable : r.calls r.factory = true

variable {S : Type} {w t : World S} {r : Realm} {p : Program}

theorem Live.keep (h : Live r p w) (ex : w.extendsHeap t) : Live r p t :=
  ⟨h.clean.preserved ex,h.global.preserved ex,TemporalBrand.keeps ex h.method,h.callable⟩

theorem Live.lookup (strict : Bool) (h : Live r p w) :
    TemporalBuiltin.Resolved strict w.heap r.root r.factory p.factory :=
  TemporalBuiltin.resolved strict (.method h.global.site.first h.method)

namespace Example
open TemporalInvalid.Example (box)

def realm : Realm :=
  ⟨⟨⟨0,1,2,3,fun _ => 4,5,fun i => i == 3 || i == 5 || i == 7 || i == 9 || i == 10⟩,6,7⟩,⟨8,9⟩,10⟩

def ctor := (TemporalBuiltin.Example.owner 4).put (key "from") (.data (.object 10) true false true)

def world (p : Program) : World Unit :=
  ⟨⟨[box p.kind.family.name 3,{}, {},ctor,box "with" 5,{},box "constructor" 7,{},
      box "constructor" 9,{},{}],()⟩,fun _ => none,0⟩

theorem live (p : Program) : Live realm p (world p) := by
  refine ⟨⟨{},rfl,rfl,fun _ => rfl⟩,⟨⟨?_,?_,?_,rfl,?_⟩,?_,by decide⟩,?_,rfl⟩
  · exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
  · exact ⟨ctor,rfl,rfl⟩
  · exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
  · exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
  · exact ⟨box _ _,rfl,Object.own_put _ _ _⟩
  · exact ⟨ctor,rfl,Object.own_put _ _ _⟩

end Example

abbrev Calendars := ObjectId → Option Civil.System

def put (store : Calendars) (i : ObjectId) (s : Civil.System) : Calendars :=
  fun j => if j = i then some s else store j

structure At (r : Realm) (p : Program) (v : DateValue) (w : World S) (store : Calendars)
    (i : ObjectId) : Prop where
  node : w.heap.node i = some {prototype := some (r.prototype p.kind.family)}
  slot : w.internal i = some (v.payload p.kind)
  brand : w.slots i p.kind.family
  calendar : store i = some p.system

variable {v : DateValue} {i j : ObjectId} {store : Calendars}

theorem At.keep (h : At r p v w store i) (ex : w.extendsHeap t) : At r p v t store i := by
  obtain ⟨node,slot⟩ := ex.2 _ _ h.node
  refine ⟨node,slot.trans h.slot,?_,h.calendar⟩
  rw [World.slots,slot]
  exact h.brand

theorem At.fresh (h : At r p v w store i) (new : w.heap.node j = none) : i ≠ j := by
  intro eq
  rw [← eq,h.node] at new
  contradiction

theorem At.other (h : At r p v w store i) (ne : i ≠ j) :
    At r p v w (put store j p.system) i := by
  refine ⟨h.node,h.slot,h.brand,?_⟩
  rw [put,ite_eq_right ne,h.calendar]

theorem At.method (h : At r p v w store i) (live : Live r p w) :
    ∀ call, Get call w.heap i (key "with") (.object i) 2
      (.normal (.object r.fn),w.heap) := by
  intro call
  obtain ⟨obj,node,own⟩ := live.global.site.method
  exact ⟨_,Search.parent h.node rfl rfl (.own node own),Objects.Read.data⟩

theorem At.enter (h : At r p v w store i) (args : List Objects.Value)
    (next : ObjectId → List Objects.Value → Heap S → Option (Outcome S Unit)) :
    Objects.Temporal.enter w.slots (.require p.kind.family) (.object i) args w.heap next =
      next i args w.heap := accepted h.brand _ _ _

theorem allocated {f : Fields} (r : Realm) (store : Calendars)
    (built : Resolved f p.system p.kind v)
    (new : World.Created w r.prototype (v.payload p.kind) i t) :
    At r p v t (put store i p.system) i := by
  obtain ⟨_,_,node,slot,brand,_⟩ := new
  rw [built.projection.family] at node brand
  exact ⟨node,slot,brand,ite_eq_left rfl⟩

end JsProof.Test262.TemporalMerge
