import Test262TemporalInstantBoundsEdge

/-!
The helper needs the real inherited equals method in addition to both constructor paths and the prototype checks. Preserve the prototype and the instant slot of each earlier object as the world grows.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalInstantBounds
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V key)
open TemporalInstantInput (Entry Steps Caught)
open TemporalAccessor (Source Converted)
open TemporalBuiltin (ValueSlot)
open TemporalInstantInput (Realm Live)
variable {S : Type} {r : Realm} {w t z : World S} {fn i j k : ObjectId} {n m : Int}

structure Ready (r : Realm) (fn : ObjectId) (w : World S) : Prop where
  realm : Live r w
  equals : ValueSlot w.heap (r.proto .instant) "equals" fn
  callable : r.calls fn = true

theorem Ready.later (h : Ready r fn w) (ext : w.extendsHeap t) : Ready r fn t :=
  ⟨h.realm.later ext,TemporalBrand.keeps ext h.equals,h.callable⟩

structure Present (r : Realm) (w : World S) (i : ObjectId) (n : Int) : Prop where
  node : w.heap.node i = some {prototype := some (r.proto .instant)}
  slot : w.internal i = some (.instant n)
  valid : validInstant n = true

theorem present (made : World.Created w r.proto (.instant n) i t) :
    Present r t i n := ⟨made.2.2.1,made.2.2.2.1,made.1⟩

theorem Present.later (h : Present r w i n) (ext : w.extendsHeap t) :
    Present r t i n :=
  ⟨(ext.2 _ _ h.node).1,(ext.2 _ _ h.node).2.trans h.slot,h.valid⟩

theorem Present.distinct (h : Present r w i n)
    (c : World.Created w r.proto (.instant m) j t) : i ≠ j := by
  intro eq
  cases eq
  have absent := c.2.1
  rw [h.node] at absent
  cases absent

theorem Present.brand (h : Present r w i n) : w.slots i .instant = true := by
  rw [World.slots,h.slot]; rfl

theorem Present.instanceOf (h : Present r w i n) (live : Ready r fn w) :
    Target.Instance w.heap r.ctor i :=
  Target.instance_of (IntrinsicOwn.HasSlot.read live.realm.ns.prototype _)
    (.found (Target.parentOf h.node rfl))

theorem Present.method (h : Present r w i n) (live : Ready r fn w) :
    ∀ call, Get call w.heap i (key "equals") (.object i) 2 (.normal (.object fn),w.heap) := by
  obtain ⟨_,parent,own⟩ := live.equals
  intro call
  exact ⟨_,Search.parent h.node rfl rfl (.own parent own),Objects.Read.data⟩

namespace Fixture
open TemporalInstantInput.Example (root ctor kind err data)

def calls (i : Nat) := decide (i = 1 ∨ (3 ≤ i ∧ i ≤ 8) ∨ i = 10 ∨ i = 12 ∨ i = 14)
def realm : Realm := ⟨⟨0,1,fun _ => 2,3,4,calls⟩,5,6,7,err,fun a => err a+1⟩
def proto := TemporalInstantInput.Example.proto.put (key "equals") (data 14)
def world : World Unit :=
  ⟨⟨[root,ctor,proto,{},{},{},{},{},{},kind 8,{},kind 10,{},kind 12,{}],()⟩,fun _ => none,0⟩

theorem ready : Ready realm 14 world := by
  have owner : ValueSlot world.heap 0 "Instant" 1 := ⟨root,rfl,rfl⟩
  have prototype : TemporalBuiltin.PrototypeSlot world.heap 1 2 := ⟨ctor,rfl,rfl⟩
  have factory : ValueSlot world.heap 1 "from" 3 := ⟨ctor,rfl,rfl⟩
  refine ⟨⟨⟨owner,prototype,factory,⟨proto,rfl,rfl⟩,rfl,rfl,rfl⟩,
    ⟨owner,prototype,factory,⟨proto,rfl,rfl⟩,rfl,rfl,rfl⟩,
    ⟨ctor,rfl,rfl⟩,⟨ctor,rfl,rfl⟩,⟨rfl,rfl⟩,?_,
    TemporalInstantInput.Example.live.distinct,by decide⟩,⟨proto,rfl,rfl⟩,rfl⟩
  intro k
  cases k with
  | type => exact ⟨kind 8,rfl,rfl⟩
  | «syntax» => exact ⟨kind 12,rfl,rfl⟩
  | range => exact ⟨kind 10,rfl,rfl⟩

end Fixture

end JsProof.Test262.TemporalInstantBounds
