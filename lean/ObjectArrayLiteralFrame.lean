import ObjectArrayLiteral
import ObjectRules

/-! Shape, identity and frame laws for nested literals. Reading an own
cell ignores the prototype. Elisions delegate the original receiver to
the prototype, even if it carries a non-writable inherited index. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects.Arrays
open Assign

variable {S : Type} {f : Factory S} {h t : Heap S} {es : Contents}
  {xs : Slots} {i j id : ObjectId} {o : Object}

theorem Factory.blank_node (f : Factory S) (h : Heap S) :
    (f.reserve h).node h.nodes.length = some f.blank := h.node_allocate f.blank

theorem Factory.preserves (f : Factory S) (prior : h.node i = some o) :
    (f.reserve h).node i = some o := Heap.allocate_preserves prior f.blank

theorem Accumulates.length (done : Accumulates f h es xs t) : xs.length = es.length := by
  induction done with
  | empty => rfl
  | hole _ ih | item _ ih | nested _ _ _ _ ih => rw [List.length_cons,ih,Contents.length]

theorem Accumulates.frame (done : Accumulates f h es xs t) (prior : h.node i = some o) :
    t.node i = some o := by
  induction done with
  | empty => exact prior
  | hole _ ih | item _ ih => exact ih prior
  | nested _ _ _ inner rest =>
    apply rest
    rw [Heap.node_setNode_other _ (Nat.ne_of_lt (Heap.node_lt prior))]
    exact inner (f.preserves prior)

theorem Creates.frame (done : Creates f h es id t) (prior : h.node i = some o) :
    t.node i = some o := by
  obtain ⟨rfl,_,_,_,steps,_,rfl⟩ := done
  rw [Heap.node_setNode_other _ (Nat.ne_of_lt (Heap.node_lt prior))]
  exact steps.frame (f.preserves prior)

theorem Creates.fresh (done : Creates f h es id t) : h.node id = none := by
  rw [done.1]
  exact h.allocate_fresh f.blank

theorem Creates.result (done : Creates f h es id t) :
    ∃ u values obj, Accumulates f (f.reserve h) es values u ∧ t.node id = some obj ∧
      values.length = es.length ∧ lengthOf obj = some (es.length,true) ∧
      obj.prototype = f.prototype ∧
      ∀ index, index < maxLength →
        obj.own (indexKey index) = (slot values index).map Descriptor.fresh := by
  obtain ⟨rfl,values,u,obj,steps,made,rfl⟩ := done
  have base := steps.frame (f.blank_node h)
  have len := (literal_length made).1
  rw [steps.length] at len
  exact ⟨u,values,obj,steps,Heap.node_setNode base _,steps.length,len,
    (literal_length made).2,literal_slot made⟩

theorem own_cell {proto : Option ObjectId} {v : Value} {k : Nat}
    (node : h.node id = some o) (made : literal proto xs = some o)
    (small : k < maxLength) (filled : slot xs k = some v)
    (call : Calls S) (fuel : Nat) :
    Get call h id (indexKey k) (.object id) (fuel+1) (.normal v,h) := by
  have own := literal_slot made k small
  rw [filled] at own
  exact ⟨_,.own node own,.data⟩

theorem elision {call : Calls S} {proto : ObjectId} {k fuel : Nat} {result : Outcome S Value}
    (node : h.node id = some o) (made : literal (some proto) xs = some o)
    (small : k < maxLength) (absent : slot xs k = none)
    (parent : Get call h proto (indexKey k) (.object id) fuel result) :
    Get call h id (indexKey k) (.object id) (fuel+1) result := by
  have missing := literal_slot made k small
  rw [absent] at missing
  obtain ⟨hit,path,observed⟩ := parent
  exact ⟨hit,.parent node missing (literal_length made).2 path,observed⟩

theorem inherited_hole {proto : ObjectId} {parent : Object} {k fuel : Nat}
    {v : Value} {w e c : Bool}
    (node : h.node id = some o) (made : literal (some proto) xs = some o)
    (small : k < maxLength) (absent : slot xs k = none)
    (target : h.node proto = some parent)
    (property : parent.own (indexKey k) = some (.data v w e c))
    (call : Calls S) :
    Get call h id (indexKey k) (.object id) (fuel+2) (.normal v,h) :=
  elision node made small absent ⟨_,.own target property,.data⟩

end JsProof.Objects.Arrays
