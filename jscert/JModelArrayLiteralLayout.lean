import JModelArrayLiteralTree

/-! Separate the nested allocation proof from the parent's subsequent entries.
The constructor premises pin the sibling's starting heap to the child's commit. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.JSCert.Registered.ArrayLiteralVM
open Objects
open Flow (Runs)
open Flow.Linear (machine effect fetch sequence require require_iff)
open Objects.Arrays (Factory Contents Slots)

variable {S : Type} {f : Factory S} {h t : Heap S} {i : ObjectId}
  {xs : Slots} {es : Contents}

theorem cells_iff : Runs machine (cells f es) h xs t ↔ Arrays.Accumulates f h es xs t := by
  induction es generalizing h xs t with
  | empty =>
    constructor
    · intro done
      change Runs _ (.done []) _ _ _ at done
      cases done
      exact .empty
    · intro done
      cases done
      exact .done
  | hole tail ih =>
    rw [cells,prepended]
    constructor
    · rintro ⟨_,more,rfl⟩
      exact .hole (ih.mp more)
    · intro done
      cases done with
      | hole more => exact ⟨_,ih.mpr more,rfl⟩
  | item v tail ih =>
    rw [cells,prepended]
    constructor
    · rintro ⟨_,more,rfl⟩
      exact .item (ih.mp more)
    · intro done
      cases done with
      | item more => exact ⟨_,ih.mpr more,rfl⟩
  | nested child tail left right =>
    rw [cells,Runs.bind_iff]
    constructor
    · rintro ⟨j,u,head,rest⟩
      obtain ⟨rfl,inner,v,obj,ran,made,rfl⟩ := nested_iff.mp head
      obtain ⟨_,more,rfl⟩ := prepended.mp rest
      exact .nested (left.mp ran) made (right.mp more)
    · intro done
      cases done with
      | nested inner made more =>
        exact ⟨_,_,nested_iff.mpr ⟨rfl,_,_,_,left.mpr inner,made,rfl⟩,
          prepended.mpr ⟨_,right.mpr more,rfl⟩⟩

theorem created : Runs machine (create f es) h i t ↔ Arrays.Creates f h es i t := by
  rw [create,nested_iff]
  constructor
  · rintro ⟨eq,xs,u,obj,ran,made,post⟩
    exact ⟨eq,xs,u,obj,cells_iff.mp ran,made,post⟩
  · rintro ⟨eq,xs,u,obj,ran,made,post⟩
    exact ⟨eq,xs,u,obj,cells_iff.mpr ran,made,post⟩

theorem inherited {p k : Nat} {obj : Object} {v : Objects.Value} {w e c : Bool}
    (run : Runs machine (create f es) h i t)
    (parent : f.prototype = some p) (prior : h.node p = some obj)
    (index : k < Arrays.maxLength)
    (data : obj.own (Assign.indexKey k) = some (.data v w e c))
    {after : Heap S} (aligned : after.nodes = t.nodes) :
    ∃ u ys o, Runs machine (cells f es) (f.reserve h) ys u ∧
      after.node i = some o ∧ Arrays.lengthOf o = some (es.length,true) ∧
      o.own (Assign.indexKey k) = (Arrays.slot ys k).map Descriptor.fresh ∧
      ∀ call, Get call after i (Assign.indexKey k) (.object i) after.nodes.length
        (.normal ((Arrays.slot ys k).getD v),after) := by
  have done := created.mp run
  obtain ⟨u,ys,o,ran,node,_,length,proto,own⟩ := done.result
  have current : after.node i = some o := by rw [Heap.node,aligned]; exact node
  have saved : after.node p = some obj := by rw [Heap.node,aligned]; exact done.frame prior
  refine ⟨_,_,_,cells_iff.mpr ran,current,length,own k index,?_⟩
  intro call
  have enough : 2 ≤ after.nodes.length := by
    have lt : p < i := done.1.symm ▸ Heap.node_lt prior
    exact Nat.le_trans (Nat.succ_le_succ (Nat.le_trans (Nat.succ_pos p) lt)) (Heap.node_lt current)
  have eq : after.nodes.length = after.nodes.length - 2 + 2 := (Nat.sub_add_cancel enough).symm
  rw [eq]
  have field := own k index
  cases slot : Arrays.slot ys k with
  | some a =>
    rw [slot] at field
    exact ⟨_,.own current field,.data⟩
  | none =>
    rw [slot] at field
    exact ⟨_,.parent current field (proto.trans parent) (.own saved data),.data⟩

end JsProof.JSCert.Registered.ArrayLiteralVM
