import Test262TemporalCalendarClockSyntax

/-!
Keep distinct function identities for the static factory, prototype
method and calendar getter. The fields object has no Temporal slots.
The resulting initialized receiver is shared across all iterations.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalCalendarClock
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key ascii)
open TemporalInvalid (Realm Ready text)
open TemporalCalendarInput (Route Intrinsics Context)
open TemporalTypes (Bag Clean order scan)
open TemporalFactoryOption (FromFields fields)
open Objects.Temporal.CalendarInput (usesISO)

variable {S : Type} {r : Realm} {w z u t : World S} {a : Intrinsics}
  {fn i j : ObjectId} {strict : Bool} {p : Program} {v : Payload}

structure Live (r : Realm) (a : Intrinsics) (fn : ObjectId) (p : Program) (w : World S) : Prop where
  method : TemporalCalendarInput.Live r a (route p) w
  factory : TemporalBuiltin.ValueSlot w.heap r.ctor "from" fn
  calls : r.calls fn = true
  clean : Clean r w

theorem Live.more (h : Live r a fn p w) (e : w.extendsHeap t) : Live r a fn p t :=
  ⟨h.method.more e,TemporalBrand.keeps e h.factory,h.calls,h.clean.preserved e⟩

namespace Example
open TemporalInvalid.Example (box)
open TemporalCalendarInput.Example (proto extra)

def realm : Realm :=
  ⟨⟨0,1,2,3,fun _ => 4,5,fun i => [3,5,7,9,10,11].contains i⟩,6,7⟩

def owner := (TemporalBuiltin.Example.owner 4).put (key "from") (.data (.object 11) true false true)

def world (p : Program) : World Unit :=
  ⟨⟨[box p.family.name 3,{}, {},owner,proto,{},
     box "constructor" 7,{},box "constructor" 9,{},{},{}],()⟩,fun _ => none,0⟩

theorem live (p : Program) : Live realm extra 11 p (world p) :=
  ⟨⟨⟨⟨box _ _,rfl,Object.own_put _ _ _⟩,⟨owner,rfl,rfl⟩,fun _ => ⟨proto,rfl,rfl⟩,rfl,rfl,
     ⟨box _ _,rfl,Object.own_put _ _ _⟩⟩,⟨box _ _,rfl,Object.own_put _ _ _⟩,by decide,
     ⟨proto,rfl,Object.own_put _ _ _⟩,rfl⟩,
    ⟨owner,rfl,Object.own_put _ _ _⟩,rfl,⟨{},rfl,rfl,fun _ => rfl⟩⟩

end Example

structure Factory (strict : Bool) (r : Realm) (fn : ObjectId) (p : Program)
    (w : World S) (i : ObjectId) (u : World S) : Prop where
  resolved : TemporalBuiltin.Resolved strict w.heap r.root fn (target p)
  callable : r.calls fn = true
  allocate : ∃ j z v, TemporalTypes.Made r w p.bag j z ∧ TemporalTypes.Stored r p.bag j z ∧
    TemporalTypes.Access z j p.bag (order false p.family) .proceed ∧
    FromFields p.bag p.family v ∧ v.family = p.family ∧ z.Created r.prototype v i u

theorem instanceValue (strict : Bool) (h : Live r a fn p w) (ok : Checked p) :
    ∃ i u, Factory strict r fn p w i u ∧ Context r a (route p) i u ∧ w.extendsHeap u := by
  obtain ⟨j,z,made,stored,wz⟩ := TemporalTypes.made r w p.bag
  have reads := TemporalTypes.access stored (h.clean.preserved wz) ok.reads
  obtain ⟨v,_,regulated,fam⟩ := ok.value
  obtain ⟨i,u,_,created⟩ := World.created z r.prototype regulated.valid
  have ready : Ready r u p.family i :=
    ⟨v,created.2.2.2.1,fam,created.1,by rw [← fam]; exact created.2.2.1⟩
  have wu := World.append wz created.2.2.2.2.2.2
  have live := h.method.more wu
  refine ⟨_,_,⟨?_,h.calls,j,z,v,made,stored,reads,regulated,fam,created⟩,
    ⟨live,⟨live.fn,fun _ => ready⟩,ok.method⟩,wu⟩
  exact TemporalBuiltin.resolved strict (.method h.method.fn.owner h.factory)

end JsProof.Test262.TemporalCalendarClock
