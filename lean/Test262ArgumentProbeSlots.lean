import Test262ArgumentProbeState

/-! Creation, identity and access laws for every input list. The
restricted callee throws on reads and writes. Enumeration and own keys
inspect the descriptor without invoking either accessor. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentProbes
open Objects DescriptorScripts

open ArgumentScripts

def localObject (strict : Bool) (vs : List V) :=
  withMethods strict (Arguments.visible root vs) (if strict then poison else fn) iter

theorem activation_node (strict : Bool) (vs : List V) :
    (activation strict vs).node arg = some (localObject strict vs) := by rfl

theorem activation_callee (strict : Bool) (vs : List V) :
    (localObject strict vs).own calleeKey =
      some (calleeDescriptor strict (if strict then poison else fn)) :=
  own_callee ..

theorem activation_length (strict : Bool) (vs : List V) :
    (localObject strict vs).own Assign.lengthKey = some (Arguments.size vs.length) := by
  rw [localObject,own_other (by decide) (by decide),Arguments.initial_length]

theorem activation_iterator (strict : Bool) (vs : List V) :
    (localObject strict vs).own (.symbol 0) =
      some (.data (.object iter) true false true) := own_iterator ..

variable {strict : Bool} {vs : List V} {k : Key} {d : Descriptor}

theorem find_local (hit : (localObject strict vs).own k = some d) :
    search (activation strict vs) arg k (activation strict vs).nodes.length =
      some (some ⟨arg,d⟩) := by
  change search _ _ _ 6 = _
  simp only [search,activation_node,hit]

theorem read_local (hit : (localObject strict vs).own k = some d) :
    read (activation strict vs) arg k =
      some (readDescriptor ArgumentProbes.invoke (activation strict vs) (.object arg) (some d)) := by
  rw [read,Objects.get,find_local hit]
  rfl

theorem length_read (strict : Bool) (vs : List V) :
    read (activation strict vs) arg Assign.lengthKey =
      some (.normal (.primitive (.number (.ofNat vs.length))),activation strict vs) :=
  read_local (activation_length strict vs)

theorem callee_sloppy (vs : List V) :
    read (activation false vs) arg calleeKey = some (.normal (.object fn),activation false vs) :=
  read_local (activation_callee false vs)

theorem callee_strict (vs : List V) :
    read (activation true vs) arg calleeKey = some (.typeError,activation true vs) :=
  read_local (activation_callee true vs)

theorem restricted_write {h : Store} {i : ObjectId} {o : Object} (v : V)
    (node : h.node i = some o) (getter : o.own calleeKey = some (calleeDescriptor true poison)) :
    put true h i .callee v = some (.typeError,h) := by
  have enough : 0 < h.nodes.length := Nat.lt_of_le_of_lt (Nat.zero_le i) (Heap.node_lt node)
  have found : search h i calleeKey h.nodes.length = some (some ⟨i,calleeDescriptor true poison⟩) := by
    cases size : h.nodes.length with
    | zero => rw [size] at enough; cases enough
    | succ => simp only [search,node,getter]
  rw [put,Slot.key,Objects.set,found]
  rfl

theorem callee_after_allocation (vs : List V) (freshObj : Object) :
    let (i,h) := (activation true vs).allocate freshObj
    put true h arg .callee (.object i) = some (.typeError,h) :=
  restricted_write _ (Heap.allocate_preserves (activation_node true vs) freshObj)
    (activation_callee true vs)

theorem strict_delete (vs : List V) :
    remove true (activation true vs) .callee = some (.typeError,activation true vs) := by
  have denied : Test262.Properties.delete (activation true vs) arg calleeKey =
      some (.normal false,activation true vs) := by
    simp only [Test262.Properties.delete,activation_node,activation_callee,calleeDescriptor,
      ite_true,Descriptor.configurable,Bool.false_eq_true,ite_false]
  exact Assign.bind_some_iff.mpr ⟨_,denied,rfl⟩

theorem sloppy_delete (vs : List V) :
    remove false (activation false vs) .callee = some (.normal (boolean true),
      (activation false vs).setNode arg ((localObject false vs).erase calleeKey)) := by
  simp only [remove,Slot.key,Test262.Properties.delete,activation_node,activation_callee]
  rfl

end JsProof.Test262.ArgumentProbes
