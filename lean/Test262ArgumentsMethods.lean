import Test262ArgumentsRules

/-! Call-local built-ins and deletion. The callee and iterator identities
are distinct, and neither can shadow an existing argument. A rejected
deletion has the same post-state under both strictness modes. Successful
deletion removes a mapped entry even when the index is subsequently reused. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000

namespace JsProof.Test262.ArgumentScripts
open Objects DescriptorScripts

variable {strict : Bool} {h : Store} {i f iter : ObjectId} {o : Object}
  {v : V} {l : Link} {en : Bool}

theorem own_callee (strict : Bool) (o : Object) (f iter : ObjectId) :
    (withMethods strict o f iter).own calleeKey = some (calleeDescriptor strict f) := by
  rw [withMethods,Object.own_put_other _ (show calleeKey ≠ .symbol 0 by intro e; cases e),
    Object.own_put]

theorem own_iterator (strict : Bool) (o : Object) (f iter : ObjectId) :
    (withMethods strict o f iter).own (.symbol 0) =
      some (.data (.object iter) true false true) := Object.own_put ..

theorem own_other {key : Key} (other : key ≠ calleeKey) (different : key ≠ .symbol 0) :
    (withMethods strict o f iter).own key = o.own key := by
  rw [withMethods,Object.own_put_other _ different,Object.own_put_other _ other]

theorem install_fresh (node : h.node i = some o) (strict : Bool) :
    ∃ f iter, f ≠ iter ∧ (installMethods strict h i).node i = some (withMethods strict o f iter) ∧
      (installMethods strict h i).extra.arrayValues = some iter := by
  let g : Object := { normalObject with extensible := !strict }
  let a := h.allocate g
  let b := a.2.allocate normalObject
  have live := Heap.allocate_preserves (Heap.allocate_preserves node g) normalObject
  rw [installMethods,node]
  refine ⟨a.1,b.1,?_,Heap.node_setNode live _,rfl⟩
  change h.nodes.length ≠ (h.nodes ++ [g]).length
  rw [List.length_append,List.length_singleton]
  exact Nat.ne_of_lt (Nat.lt_succ_self _)

theorem parameters_nodes (h : Store) (xs : List String) (args : List V) :
    (parameters h xs args).nodes = h.nodes := by
  induction xs generalizing h args with
  | nil => rfl
  | cons _ _ ih => rw [parameters,ih]; rfl

theorem declared_nodes (h : Store) (body : List Statement) :
    (body.foldl declared h).nodes = h.nodes := by
  induction body generalizing h with
  | nil => rfl
  | cons s _ ih =>
    rw [List.foldl_cons,ih]
    have reserve_nodes (x : String) : (reserve h x).nodes = h.nodes := by
      unfold reserve
      split <;> rfl
    cases s <;> first | rfl | exact reserve_nodes _

theorem setup_nodes (strict : Bool) (p : Program) (vs : List V) (h : Store) (i : ObjectId) :
    (setup strict p vs h i).heap.nodes = (installMethods strict h i).nodes := by
  unfold setup
  simp only [declared_nodes,parameters_nodes]
  rfl

theorem setup_properties (node : h.node i = some o) (strict : Bool) (p : Program) (vs : List V) :
    ∃ f iter stored, f ≠ iter ∧ (setup strict p vs h i).heap.node i = some stored ∧
      stored.own calleeKey = some (calleeDescriptor strict f) ∧
      stored.own (.symbol 0) = some (.data (.object iter) true false true) ∧
      ∀ k, k ≠ calleeKey → k ≠ .symbol 0 → stored.own k = o.own k := by
  obtain ⟨f,iter,different,hit,_⟩ := install_fresh node strict
  refine ⟨f,iter,_,different,?_,own_callee strict o f iter,own_iterator strict o f iter,
    fun _ dif ne => own_other dif ne⟩
  unfold Heap.node
  rw [setup_nodes]
  exact hit

theorem delete_rejected (node : h.node i = some o) (live : o.own l.key = some (.data v true en false))
    (recv : receiver h (.object i) = some i) (visible : accessible h i l.key = true) :
    erase false h (.object i) l.key = some (.normal (boolean false),h) ∧
    erase true h (.object i) l.key = some (.typeError,h) ∧
    updatedBinding o l v = ⟨v,true⟩ := by
  have denied : Test262.Properties.delete h i l.key = some (.normal false,h) := by
    simp only [Test262.Properties.delete,node,live,Descriptor.configurable, Bool.false_eq_true, ite_false]
  refine ⟨?_,?_,?_⟩
  · exact Assign.bind_some_iff.mpr ⟨i,recv,guard_then.mpr ⟨visible,
      Assign.bind_some_iff.mpr ⟨_,denied,rfl⟩⟩⟩
  · exact Assign.bind_some_iff.mpr ⟨i,recv,guard_then.mpr ⟨visible,
      Assign.bind_some_iff.mpr ⟨_,denied,rfl⟩⟩⟩
  · rw [updatedBinding,live]
    rfl

theorem delete_accepted (node : h.node i = some o) (live : o.own l.key = some (.data v true en true))
    (recv : receiver h (.object i) = some i) (visible : accessible h i l.key = true) (mode : Bool) :
    erase mode h (.object i) l.key = some (.normal (boolean true),h.setNode i (o.erase l.key)) ∧
    (h.setNode i (o.erase l.key)).node i = some (o.erase l.key) ∧
    updatedBinding (o.erase l.key) l v = ⟨v,false⟩ := by
  obtain ⟨gone,changed,_⟩ := Test262.Properties.delete_present node live rfl
  exact ⟨Assign.bind_some_iff.mpr ⟨i,recv,guard_then.mpr ⟨visible,
    Assign.bind_some_iff.mpr ⟨_,gone,rfl⟩⟩⟩,changed,Arguments.sync_delete o l.key v⟩

end JsProof.Test262.ArgumentScripts
