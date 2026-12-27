import Test262AsyncPromisePrototypeObjects
import Test262AsyncDelta

/-!
Own array creation leaves the accessor log untouched and creates data properties even in the presence of an inherited throwing setter. A control using ordinary assignment to a hole calls that setter with the child receiver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false

namespace JsProof.Test262.AsyncPromisePrototype
open Objects (Key Object Descriptor ObjectId)
open Objects.Assign (indexKey)
open Objects.Arrays (lengthOf maxLength)

variable {h t : Heap} {id : ObjectId} {xs : List Objects.Value}

theorem slot (ok : allocate h id xs = some t) : t.extra = h.extra ∧
    ∃ o, t.node id = some o ∧ o.prototype = some proto ∧
      lengthOf o = some (xs.length,true) ∧
      ∀ i, i < maxLength → o.own (indexKey i) =
        (Objects.Arrays.slot (xs.map some) i).map Descriptor.fresh := by
  unfold allocate at ok
  obtain ⟨_,node,ok⟩ := Async.bind_some ok
  obtain ⟨o,lit,ok⟩ := Async.bind_some ok
  cases ok
  obtain ⟨len,prototype⟩ := Objects.Arrays.literal_length lit
  rw [List.length_map] at len
  exact ⟨rfl,o,Objects.Heap.node_setNode node o,prototype,len,Objects.Arrays.literal_slot lit⟩

theorem slot_frame (ok : allocate h id xs = some t) {other : ObjectId} (ne : other ≠ id) :
    t.node other = h.node other := by
  unfold allocate at ok
  obtain ⟨_,_,ok⟩ := Async.bind_some ok
  obtain ⟨_,_,ok⟩ := Async.bind_some ok
  cases ok
  exact Objects.Heap.node_setNode_other _ ne _

theorem first (v : Objects.Value) (ok : allocate h id [v] = some t) :
    t.extra = h.extra ∧ ∃ o, t.node id = some o ∧ o.own zero = some (.fresh v) ∧
      lengthOf o = some (1,true) := by
  obtain ⟨same,o,atId,_,len,cells⟩ := slot ok
  exact ⟨same,o,atId,cells 0 (by decide),len⟩

def setterObject := Objects.Arrays.withLength
  (blank.put zero (.accessor none (some setter) false false)) 1 true
def protectedHeap := initial.setNode proto setterObject

set_option exponentiation.threshold 4096 in
set_option maxRecDepth 8000 in
theorem indexed : installSetter initial = some protectedHeap ∧
    setterObject.own zero = some (.accessor none (some setter) false false) ∧
    lengthOf setterObject = some (1,true) := ⟨rfl,rfl,rfl⟩

def occupied (v : Objects.Value) := Objects.Arrays.build (some proto) 1 [some v]
def vacant := Objects.Arrays.build (some proto) 0 []

theorem create_own (v : Objects.Value) :
    allocate protectedHeap source [v] = some (protectedHeap.setNode source (occupied v)) ∧
    get (protectedHeap.setNode source (occupied v)) source zero =
      some (.normal v,protectedHeap.setNode source (occupied v)) := ⟨rfl,rfl⟩

theorem assign_calls (v : Objects.Value) :
    let h := protectedHeap.setNode source vacant
    Objects.set calls h source zero v (.object source) 2 =
      some (.throwValue (.object 8),{ h with extra := [⟨setter,.object source,[v]⟩] }) := rfl

theorem installed_survives {base : Object} (before : h.node proto = some base)
    (ne : id ≠ proto) (ok : allocate h id xs = some t) : t.node proto = some base := by
  rw [slot_frame ok (Ne.symm ne),before]

end JsProof.Test262.AsyncPromisePrototype
