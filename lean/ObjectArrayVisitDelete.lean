import ObjectArrayCallbackTrace
import ObjectArrayIndex
import ObjectDelete

/-!
After a configurable own slot is deleted, the next probe uses the
original receiver but can now see its parent. If the prototype chain
has no such key, callback methods skip the slot. Deletion of an
index alone cannot shorten the receiver.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.ArrayCallback.VisitDelete
open Values

open Assign (lengthKey indexKey)
variable {S : Type} {h t : Heap S} {i j k : Nat} {o p : Object}
  {v : Value} {w e c : Bool}

theorem length_frame (del : Deletion.Removed h i (indexKey k) (.normal true,t))
    (valid : k < Arrays.maxLength) (src : h.node i = some o) :
    ∃ z, t.node i = some z ∧ z.own (indexKey k) = none ∧
      z.own lengthKey = o.own lengthKey ∧ Arrays.lengthOf z = Arrays.lengthOf o := by
  obtain ⟨_,z,found,kept,empty,_,_,frame⟩ := del.gone
  rw [src] at found
  cases found
  have same := frame lengthKey (Ne.symm (Arrays.indexKey_not_length valid))
  exact ⟨z,kept,empty,same,by rw [Arrays.lengthOf,same]; rfl⟩

theorem parent (del : Deletion.Removed h i (indexKey k) (.normal true,t))
    (src : h.node i = some o) (links : o.prototype = some j) (ne : j ≠ i)
    (proto : h.node j = some p) (slot : p.own (indexKey k) = some (.data v w e c)) :
    Search t i (indexKey k) t.nodes.length (some ⟨j,.data v w e c⟩) := by
  obtain ⟨_,z,found,kept,empty,chain,_,_⟩ := del.gone
  rw [src] at found
  cases found
  have there : t.node j = some p :=
    (show t.node j = h.node j from (del.frame ne).1).trans proto
  have room : 2 ≤ t.nodes.length := by
    cases i with
    | succ i => exact Nat.le_trans (Nat.succ_le_succ (Nat.succ_pos _)) (Heap.node_lt kept)
    | zero => exact Nat.le_trans (Nat.succ_le_succ (Nat.pos_of_ne_zero ne)) (Heap.node_lt there)
  exact (Search.parent kept empty (chain.trans links) (Search.own (n:=0) there slot)).mono room

theorem exposed {call : Calls S} {box convert}
    (del : Deletion.Removed h i (indexKey k) (.normal true,t))
    (src : h.node i = some o) (links : o.prototype = some j) (ne : j ≠ i)
    (proto : h.node j = some p) (slot : p.own (indexKey k) = some (.data v w e c))
    (m : ArraySearch.Method) :
    ArraySearch.probe (ArraySearch.ordinary call box convert) m t i k =
      some (.normal (some v),t) := by
  have hit := parent del src links ne proto slot
  let a := ArraySearch.ordinary call box convert
  have yes : a.has t i (indexKey k) = some (.normal true,t) := by
    change (Objects.search t i (indexKey k) t.nodes.length).map _ = _
    rw [hit.run]; rfl
  have got : a.get t i (indexKey k) = some (.normal v,t) :=
    get_iff.mp ⟨_,hit,.data⟩
  change ArraySearch.probe a _ _ _ _ = _
  by_cases get : m = .includes
  · rw [get,ArraySearch.includes_get,ArraySearch.read,got]; rfl
  · rw [ArraySearch.present get yes,ArraySearch.read,got]; rfl

theorem hole {call : Calls S} {box convert} {m : ArraySearch.Method}
    (empty : Search t i (indexKey k) t.nodes.length none) (skip : m ≠ .includes) :
    ArraySearch.probe (ArraySearch.ordinary call box convert) m t i k =
      some (.normal none,t) := by
  apply ArraySearch.missing skip
  change (Objects.search t i (indexKey k) t.nodes.length).map _ = _
  rw [empty.run]
  rfl

theorem delete_visible {q : Loop S} {s pos tick box convert} {call : Calls S}
    (base : q.ops.base = ArraySearch.ordinary call box convert)
    (del : Deletion.Removed h q.receiver (indexKey (q.window.index pos)) (.normal true,t))
    (src : h.node q.receiver = some o) (links : o.prototype = some j) (ne : j ≠ q.receiver)
    (proto : h.node j = some p)
    (slot : p.own (indexKey (q.window.index pos)) = some (.data v w e c))
    (ran : q.tick t s pos = some tick) :
    tick.event.slot = .normal (some v) ∧
      tick.event.call = q.callFor s (q.window.index pos) v := by
  obtain ⟨⟨out,next⟩,probe,_,event⟩ := tick_iff.mp ran
  rw [Loop.probe,base,exposed del src links ne proto slot] at probe
  cases probe
  rw [event]
  exact ⟨rfl,rfl⟩

end JsProof.Objects.ArrayCallback.VisitDelete
