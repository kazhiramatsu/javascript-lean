import ObjectFrame
import ObjectKeys

set_option backward.match.sparseCases false
namespace JsProof.Objects.Tests

private def data := Key.string [120]
private def access := Key.symbol 7
private def frozen := Key.string [121]
private def marker := Key.string [0xD800]
private def old := Value.primitive (.big 10)
private def rhs := Value.object 1
private def child : Object := { prototype := some 1 }
private def parent : Object := {
  properties := [(data,.fresh old),
                 (access,.accessor (some 7) (some 8) true false),
                 (frozen,.data old false true false)]
}
private def receiver : Object := {
  extensible := false
  properties := [(data,.data old true false false)]
}
private def heap : Heap Nat := ⟨[child,parent,receiver],0⟩

-- Both callbacks write before completing. The setter throws its argument.
private def call : Calls Nat :=
  fun _ this args h =>
    let after := (h.setNode 0 (child.put marker (.fresh this)))
    let changed := { after with extra := h.extra + 1 }
    match args with
    | [] => (.normal this,changed)
    | v :: _ => (.throwValue v,changed)

theorem inherited_access :
    Get call heap 0 access (.object 2) 2
      (.normal (.object 2),⟨[child.put marker (.fresh (.object 2)),parent,receiver],1⟩) :=
  get_iff.mpr rfl

theorem partial_change :
    Set call heap 0 access rhs (.primitive .null) 2
      (.throwValue rhs,⟨[child.put marker (.fresh (.primitive .null)),parent,receiver],1⟩) :=
  set_iff.mpr rfl

theorem inherited_update :
    Set call heap 0 data rhs (.object 2) 2
      (.normal true,⟨[child,parent,receiver.put data (.data rhs true false false)],0⟩) :=
  set_iff.mpr rfl

theorem nonextensible :
    Set call heap 0 marker rhs (.object 2) 2 (.normal false,heap) :=
  set_iff.mpr rfl

theorem refused_strict :
    strictSet call heap 0 frozen rhs (.object 0) 2 = some (.typeError,heap) :=
  Set.strict_refused (after := heap) (set_iff.mpr rfl)

theorem receiver_blocks :
    Set call heap 0 data rhs (.object 1) 2
      (.normal true,heap.setNode 1 (parent.put data (.fresh rhs))) ∧
    Set call heap 2 access rhs (.object 1) 1 (.normal false,heap) :=
  ⟨set_iff.mpr rfl,set_iff.mpr rfl⟩

theorem fuel_boundary :
    get call heap 0 data (.object 0) 1 = none ∧
    get call heap 0 data (.object 0) 2 = some (.normal old,heap) :=
  ⟨rfl,rfl⟩

theorem dangling_missing :
    get call heap 4 marker (.object 0) 3 = none ∧
    get call heap 0 marker (.object 0) 2 = some (.normal .undef,heap) :=
  ⟨rfl,rfl⟩

theorem cycle_budget :
    get call (heap.setNode 0 { prototype := some 0 }) 0 marker (.object 0) 3 = none := rfl

theorem index_boundary :
    (Key.string [52,50,57,52,57,54,55,50,57,52]).arrayIndex = some 4294967294 ∧
    (Key.string [52,50,57,52,57,54,55,50,57,53]).arrayIndex = none ∧
    (Key.string [48,49]).arrayIndex = none ∧ (Key.string [45,48]).arrayIndex = none :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem key_order :
    ((parent.put (.symbol 1) (.fresh rhs)).put (.string [48]) (.fresh old)).ownKeys =
      [.string [48],data,frozen,access,.symbol 1] := rfl

end JsProof.Objects.Tests
#print axioms JsProof.Objects.Object.own_put
#print axioms JsProof.Objects.Object.own_put_other
#print axioms JsProof.Objects.Object.own_erase
#print axioms JsProof.Objects.Object.own_erase_other
#print axioms JsProof.Objects.Object.mem_creationOrder
#print axioms JsProof.Objects.Object.creationOrder_put
#print axioms JsProof.Objects.Object.creationOrder_erase
#print axioms JsProof.Objects.Object.Unique.put
#print axioms JsProof.Objects.Object.Unique.erase
#print axioms JsProof.Objects.Heap.node_lt
#print axioms JsProof.Objects.Heap.node_setNode
#print axioms JsProof.Objects.Heap.node_setNode_other
#print axioms JsProof.Objects.Heap.node_allocate
#print axioms JsProof.Objects.Heap.allocate_fresh
#print axioms JsProof.Objects.Heap.allocate_preserves
#print axioms JsProof.Objects.DecimalTail.lower
#print axioms JsProof.Objects.Key.arrayIndex_iff
#print axioms JsProof.Objects.Object.mem_ownKeys
#print axioms JsProof.Objects.Object.ownKeys_sorted
#print axioms JsProof.Objects.Object.ownKeys_stable
#print axioms JsProof.Objects.Object.ownKeys_unique
#print axioms JsProof.Objects.Search.run
#print axioms JsProof.Objects.search_iff
#print axioms JsProof.Objects.Search.pad
#print axioms JsProof.Objects.Search.mono
#print axioms JsProof.Objects.Search.deterministic
#print axioms JsProof.Objects.Search.owner
#print axioms JsProof.Objects.read_iff
#print axioms JsProof.Objects.writeData_iff
#print axioms JsProof.Objects.write_iff
#print axioms JsProof.Objects.get_iff
#print axioms JsProof.Objects.set_iff
#print axioms JsProof.Objects.Get.mono
#print axioms JsProof.Objects.Set.mono
#print axioms JsProof.Objects.Get.deterministic
#print axioms JsProof.Objects.Set.deterministic
#print axioms JsProof.Objects.ordinarySetWithOwnDescriptor
#print axioms JsProof.Objects.WriteData.effects
#print axioms JsProof.Objects.Object.replacement_spec
#print axioms JsProof.Objects.Commit.frame
#print axioms JsProof.Objects.Read.effects
#print axioms JsProof.Objects.Write.effects
#print axioms JsProof.Objects.Get.effects
#print axioms JsProof.Objects.Set.effects
#print axioms JsProof.Objects.Set.reject_preserves
#print axioms JsProof.Objects.Get.throw_origin
#print axioms JsProof.Objects.Set.throw_origin
#print axioms JsProof.Objects.Set.strict
#print axioms JsProof.Objects.Set.strict_refused
#print axioms JsProof.Objects.Set.strict_success
#print axioms JsProof.Objects.Heap.acyclic_of_rank
#print axioms JsProof.Objects.Reach.valid
#print axioms JsProof.Objects.search_total
#print axioms JsProof.Objects.get_total
#print axioms JsProof.Objects.writeData_total
#print axioms JsProof.Objects.writeDescriptor_total
#print axioms JsProof.Objects.set_total
#print axioms JsProof.Objects.Commit.forward
#print axioms JsProof.Objects.Commit.backward
#print axioms JsProof.Objects.Commit.search
#print axioms JsProof.Objects.Commit.linked
#print axioms JsProof.Objects.Commit.reach
#print axioms JsProof.Objects.Commit.acyclic
#print axioms JsProof.Objects.Commit.read_back
#print axioms JsProof.Objects.Tests.inherited_access
#print axioms JsProof.Objects.Tests.partial_change
#print axioms JsProof.Objects.Tests.inherited_update
#print axioms JsProof.Objects.Tests.nonextensible
#print axioms JsProof.Objects.Tests.refused_strict
#print axioms JsProof.Objects.Tests.receiver_blocks
#print axioms JsProof.Objects.Tests.fuel_boundary
#print axioms JsProof.Objects.Tests.dangling_missing
#print axioms JsProof.Objects.Tests.cycle_budget
#print axioms JsProof.Objects.Tests.index_boundary
#print axioms JsProof.Objects.Tests.key_order
