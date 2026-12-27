import Test262IteratorSource

/-! Object identity links the generator's private slots to the exact
prototype queried by the source. The prototype never carries these
slots itself. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000

namespace JsProof.Test262.IteratorObjects
open Objects
open StringScripts (World proto getter)
open PrimitiveHome (key)

def Source.make (x : Source) : ObjectId × World := x.world.allocate (proto x.kind.owner)
def Source.id (x : Source) := x.make.1
def Source.heap (x : Source) := x.make.2

structure Started (x : Source) : Prop where
  prepared : Prepared x x.world
  fresh : x.world.node x.id = none
  stored : x.heap.node x.id = some (proto x.kind.owner)
  parent : Lineage.objectGet StringCreation.boxes x.heap (.object x.id) =
    some (.normal (.object x.kind.owner),x.heap)
  holder : x.heap.node x.kind.owner = some (x.kind.prototype x.kind.base x.kind.nextId)
  method : x.heap.node x.kind.nextId = some (IteratorObjects.method x.kind.functionPrototype)
  identity : accepts x.id (.object x.id) = true

theorem started {x : Source} (ok : Strings.allowed x.input = true) : Started x := by
  have stored : x.heap.node x.id = some (proto x.kind.owner) :=
    x.world.node_allocate (proto x.kind.owner)
  refine ⟨prepared ok,x.world.allocate_fresh (proto x.kind.owner),stored,
    Lineage.direct_iff.mpr ⟨_,stored,rfl⟩,?_,?_,accepts_iff.mpr rfl⟩
  · cases x <;> rfl
  · cases x <;> rfl

theorem Started.owner_read {x : Source} (r : Started x) :
    Get getter x.heap x.kind.owner nextKey (.object x.kind.owner) 1
      (.normal (.object x.kind.nextId),x.heap) :=
  ⟨_,.own r.holder (d := BoxedBrand.link x.kind.nextId) rfl,.data⟩

theorem Started.inherited {x : Source} (r : Started x) :
    Get getter x.heap x.id nextKey (.object x.id) 2
      (.normal (.object x.kind.nextId),x.heap) :=
  ⟨_,.parent r.stored rfl rfl (.own r.holder (d := BoxedBrand.link x.kind.nextId) rfl),
    .data⟩

theorem Started.owner_unbranded {x : Source} (r : Started x) :
    accepts x.id (.object x.kind.owner) = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have eq := Objects.Value.object.inj (accepts_iff.mp ok)
  have fresh := r.fresh
  rw [← eq] at fresh
  have present : x.world.node x.kind.owner = some (x.kind.prototype x.kind.base x.kind.nextId) :=
    by cases x <;> rfl
  cases fresh.symm.trans present

end JsProof.Test262.IteratorObjects
