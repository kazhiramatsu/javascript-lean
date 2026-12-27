import Test262ArgumentContextStore

/-! The initial own data properties shadow even inherited setters
and inherited non-writable properties. Creating the object leaves every
existing node unchanged. The proof imposes no condition on the previous
contents of Object.prototype. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 15000

namespace JsProof.Test262.ArgumentContexts
open Objects DescriptorScripts

open ArgumentScripts

variable {h : Store} {o : Object} {i j : ObjectId}

theorem install_preserves (source : h.node i = some o) {old : Object} (other : h.node j = some old)
    (distinct : j ≠ i) (strict : Bool) :
    (installMethods strict h i).node j = some old := by
  let g : Object := { normalObject with extensible := !strict }
  have live := Heap.allocate_preserves (Heap.allocate_preserves other g) normalObject
  rw [installMethods,source]
  change (((h.allocate g).2.allocate normalObject).2.setNode i _).node j = some old
  rw [Heap.node_setNode_other _ distinct]
  exact live

theorem creation_frame (old : h.node j = some o) (strict : Bool) (x : String) (vs : List V) :
    (capture strict x vs h).node j = some o := by
  have prior := Heap.allocate_preserves old (Arguments.visible root vs)
  exact install_preserves (Heap.node_allocate h _) prior (Nat.ne_of_lt (Heap.node_lt old)) strict

theorem slots (strict : Bool) (x : String) (vs : List V) (h : Store) :
    ∃ f iter, f ≠ iter ∧ (capture strict x vs h).node h.nodes.length =
      some (withMethods strict (Arguments.visible root vs) f iter) := by
  obtain ⟨f,it,diff,hit,_⟩ := install_fresh (Heap.node_allocate h (Arguments.visible root vs)) strict
  exact ⟨f,it,diff,hit⟩

theorem shadow_length (strict : Bool) (x : String) (vs : List V) (h : Store) :
    ∃ a, (capture strict x vs h).node h.nodes.length = some a ∧
      a.own Assign.lengthKey = some (Arguments.size vs.length) := by
  obtain ⟨f,it,_,node⟩ := slots strict x vs h
  refine ⟨_,node,?_⟩
  rw [own_other (by decide) (by decide),Arguments.initial_length]

theorem shadow_first (strict : Bool) (x : String) (v : V) (vs : List V) (h : Store)
    (small : (v::vs).length ≤ Arrays.maxLength) :
    ∃ a, (capture strict x (v::vs) h).node h.nodes.length = some a ∧
      a.own (Assign.indexKey 0) = some (.fresh v) := by
  obtain ⟨f,it,_,node⟩ := slots strict x (v::vs) h
  refine ⟨_,node,?_⟩
  rw [own_other (by decide) (by decide),Arguments.initial_index _ _ _ small (by decide)]
  rfl

theorem shadow_callee (x : String) (vs : List V) (h : Store) :
    ∃ a f, (capture false x vs h).node h.nodes.length = some a ∧
      a.own calleeKey = some (.data (.object f) true false true) := by
  obtain ⟨f,it,_,node⟩ := slots false x vs h
  exact ⟨_,f,node,own_callee false _ f it⟩

end JsProof.Test262.ArgumentContexts
