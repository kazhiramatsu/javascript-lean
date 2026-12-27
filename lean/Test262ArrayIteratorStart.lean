import Test262ArrayIteratorRealm

/-! A fresh array generator preserves the already observed generator
and its prototype. The distinct concrete iterator prototypes share a
single parent by heap identity. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.ArrayIterator
open Objects
open IteratorObjects (Source)
open PrimitiveHome (key)
open StringScripts (proto getter)

theorem created (c : Context) : Created c := by
  refine ⟨rfl,c.world.allocate_fresh empty,c.world.node_allocate empty,
    ?_,?_,rfl,?_,rfl,c.array.2.allocate_fresh (proto c.owner),
    c.array.2.node_allocate (proto c.owner),?_⟩
  · cases c with
    | bare => exact get_iff.mpr rfl
    | following x => cases x <;> exact get_iff.mpr rfl
  · cases c with
    | bare => exact get_iff.mpr rfl
    | following x => cases x <;> exact get_iff.mpr rfl
  · have found : c.array.2.node 1 = some c.arrayPrototype := by
      cases c with
      | bare => rfl
      | following x => cases x <;> rfl
    exact ⟨_,.parent (c.world.node_allocate empty) rfl rfl
      (.own found (d := BoxedBrand.link c.valuesId) rfl),.data⟩
  · cases c with
    | bare => rfl
    | following x => cases x <;> rfl

theorem Created.parents {c : Context} (ok : Created c) :
    Lineage.objectGet StringCreation.boxes c.heap (.object c.iterator.1) =
      some (.normal (.object c.owner),c.heap) ∧
    Lineage.objectGet StringCreation.boxes c.heap (.object c.owner) =
      some (.normal (.object c.kind.base),c.heap) :=
  ⟨Lineage.direct_iff.mpr ⟨_,ok.generator,rfl⟩,Lineage.direct_iff.mpr ⟨_,ok.holder,rfl⟩⟩

def Preserves (x : Source) :=
  let c := Context.following x
  c.heap.node x.id = x.heap.node x.id ∧ c.heap.node x.kind.owner = x.heap.node x.kind.owner ∧
    c.heap.node x.kind.base = x.heap.node x.kind.base ∧ c.heap.node x.kind.base ≠ none

theorem preserved (x : Source) : Preserves x := by
  cases x <;> exact ⟨rfl,rfl,rfl,by intro no;cases no⟩

theorem parent {x : Source} (ok : IteratorObjects.Started x) :
    let h := (Context.following x).heap
    Lineage.objectGet StringCreation.boxes h (.object x.kind.owner) =
      some (.normal (.object x.kind.base),h) :=
  Lineage.direct_iff.mpr ⟨_,(preserved x).2.1.trans ok.holder,rfl⟩

end JsProof.Test262.ArrayIterator
