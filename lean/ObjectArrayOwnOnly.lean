import ObjectArrayInsideSet
import ObjectArrayFromWrites

/-!
CreateDataPropertyOrThrow for an empty fresh Array consults only own
descriptors. The same write as Set would fail on the inherited read-only
slot. Both subsequent test writes are below the new array length.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.Arrays.OwnOnly
open Values

open Assign Iteration

set_option exponentiation.threshold 4096

def empty (p : ObjectId) := build (some p) 0 []
def filled (p : ObjectId) (v : Value) :=
  withLength ((empty p).put (indexKey 0) (.fresh v)) 1 true

variable {S : Type} {h : Heap S} {i p : ObjectId} {old : Value} {o q : Object}

theorem create_first (child : h.node i = some (empty p)) (v : Value) :
    ArrayFrom.arrayDefine h i 0 v = some (.normal (),h.setNode i (filled p v)) := by
  rw [ArrayFrom.arrayDefine,child]
  rfl

theorem contrast {e c : Bool}
    (child : h.node i = some (empty p)) (parent : h.node p = some q)
    (readonly : q.own (indexKey 0) = some (.data old false e c))
    (v : Value) (call : Calls S) :
    Set call h i (indexKey 0) v (.object i) 2 (.normal false,h) ∧
    ArrayFrom.arrayDefine h i 0 v = some (.normal (),h.setNode i (filled p v)) ∧
    (filled p v).own (indexKey 0) = some (.fresh v) ∧
    lengthOf (filled p v) = some (1,true) :=
  ⟨⟨_,.parent child rfl rfl (.own parent readonly),.readonly⟩,create_first child v,rfl,rfl⟩

theorem write {n j : Nat} {k : Key} (node : h.node i = some o)
    (slot : o.own k = some (.fresh old)) (index : k.arrayIndex = some j)
    (inRange : j < n) (call : Calls S) (v : Value) (w : Bool) :
    Inside.perform call h i o n w k v 1 = some (.normal true,h.setNode i (o.put k (.fresh v))) := by
  rw [← Inside.ordinary node index inRange w v call]
  exact set_iff.mp ⟨_,.own node slot,.data (.replace node slot)⟩

theorem writes {n j : Nat} {k : Key} (node : h.node i = some o)
    (slot : o.own k = some (.fresh old)) (index : k.arrayIndex = some j)
    (inRange : j < n) (call : Calls S) (trial : Value) (w : Bool) :
    let changed := o.put k (.fresh trial)
    let u := h.setNode i changed
    Inside.perform call h i o n w k trial 1 = some (.normal true,u) ∧
    Inside.perform call u i changed n w k old 1 =
      some (.normal true,u.setNode i (changed.put k (.fresh old))) :=
  ⟨write node slot index inRange call trial w,
    write (Heap.node_setNode node _) (Object.own_put o k _) index inRange call old w⟩

end JsProof.Objects.Arrays.OwnOnly
