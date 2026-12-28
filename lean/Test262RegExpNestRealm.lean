import Test262RegExpNestText

/-! Keep the reachable RegExp intrinsics and project the Array
prototype to the only method used by the expected array. There is no
numeric, index or input setter on this prototype chain. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 14000
namespace JsProof.Test262.RegExpNest
open Objects
open StringScripts (World proto getter)
open RegExpIterator (functionPrototype globalId)
open RegExpModifier (ctorName)
open RegExpCursor (Method)
open PrimitiveHome (key)
open BoxedBrand (link)

def base := RegExpModifier.initial.heap
def pushId := base.nodes.length
def pushKey := key "push"
def arrayBase := (Arrays.build (some 0) 0 []).put pushKey (link pushId)
def initial : World :=
  (((base.allocate (proto functionPrototype)).2.setNode 0 {}).setNode 1 arrayBase)

def rx := initial.nodes.length
def world := (initial.allocate StringFlags.literal).2

structure Roots (h : World) : Prop where
  object : h.node 0 = some {}
  array : h.node 1 = some arrayBase
  method : h.node pushId = some (proto functionPrototype)

theorem initialized : Roots initial ∧ ctorName.Read initial ∧ RegExpModifier.proto.Read initial ∧
    (Method.exec.lookup rx).Read world ∧ initial.node globalId = some RegExpSweep.start.target :=
  ⟨⟨rfl,rfl,rfl⟩,get_iff.mpr rfl,get_iff.mpr rfl,get_iff.mpr rfl,rfl⟩

theorem Roots.grow (ok : Roots h) (o : Object) : Roots (h.allocate o).2 :=
  ⟨Heap.allocate_preserves ok.object _,Heap.allocate_preserves ok.array _,
    Heap.allocate_preserves ok.method _⟩

theorem Roots.change (ok : Roots h) (free : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ pushId)
    (o : Object) : Roots (h.setNode i o) :=
  ⟨(h.node_setNode_other (Ne.symm free.1) _).trans ok.object,
    (h.node_setNode_other (Ne.symm free.2.1) _).trans ok.array,
    (h.node_setNode_other (Ne.symm free.2.2) _).trans ok.method⟩

theorem Roots.fresh (ok : Roots h) :
    h.nodes.length ≠ 0 ∧ h.nodes.length ≠ 1 ∧ h.nodes.length ≠ pushId :=
  ⟨Nat.ne_of_gt (Heap.node_lt ok.object),Nat.ne_of_gt (Heap.node_lt ok.array),
    Nat.ne_of_gt (Heap.node_lt ok.method)⟩

theorem Roots.clear (ok : Roots h) (p : k ≠ pushKey) (d : k ≠ Assign.lengthKey) :
    Search h 1 k 2 none := by
  have absent : arrayBase.own k = none := by
    rw [arrayBase,Object.own_put_other _ p]
    change (if k = Assign.lengthKey then _ else none) = _
    exact ite_eq_right d
  exact .parent ok.array absent rfl (.missing ok.object rfl rfl)

theorem Roots.lookup (ok : Roots h) (node : h.node i = some o)
    (dense : Objects.RegExpNest.Dense s n o) :
    Get getter h i pushKey (.object i) 3 (.normal (.object pushId),h) :=
  ⟨_,.parent node (dense.free _ rfl (by decide)) dense.proto
    (.own ok.array (Object.own_put _ _ _)),.data⟩

theorem Roots.indexed (ok : Roots h) (small : n < Arrays.maxLength) :
    Search h 1 (Assign.indexKey n) 2 none :=
  ok.clear (RegExpCore.disjoint small rfl) (Arrays.indexKey_not_length small)

end JsProof.Test262.RegExpNest
