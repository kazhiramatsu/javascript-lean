import Test262DescriptorMirrorImage

/-! Two distinct properties get two distinct descriptor objects.
This also holds when their contents, including referenced function
and object identities, are identical. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.DescriptorMirror
open Objects
open DescriptorScripts (normalObject attributes)
variable {S : Type} {h t : Heap S} {o : Object} {rows : Rows} {ks : List Key}

theorem image_cons (k q : Key) (d : Descriptor) (rs : Rows) :
    (image ((q,d) :: rs)).own k = if k = q then some d else (image rs).own k := rfl

theorem Captured.absent_before (done : Captured o h ks rows t) {k i}
    (hit : (image rows).own k = some (.fresh (.object i))) : h.node i = none := by
  induction done with
  | done => cases hit
  | @take q desc tail items finish start seen rest ih =>
    rw [image_cons] at hit
    split at hit
    · cases hit
      exact Heap.allocate_fresh start (attributes desc)
    · have empty := ih hit
      cases prior : start.node i with
      | none => rfl
      | some p =>
        have bad := empty.symm.trans (Heap.allocate_preserves prior (attributes desc))
        cases bad

theorem Captured.separate (done : Captured o h ks rows t) {k q i j}
    (different : k ≠ q)
    (first : (image rows).own k = some (.fresh (.object i)))
    (second : (image rows).own q = some (.fresh (.object j))) : i ≠ j := by
  intro same
  subst j
  induction done with
  | done => cases first
  | @take key desc tail items finish start shown rest ih =>
    rw [image_cons] at first second
    split at first
    next eq =>
      cases first
      rw [ite_eq_right (fun rev => different (eq.trans rev.symm))] at second
      have bad := (rest.absent_before second).symm.trans (Heap.node_allocate start (attributes desc))
      cases bad
    next =>
      split at second
      · cases second
        have bad := (rest.absent_before first).symm.trans (Heap.node_allocate start (attributes desc))
        cases bad
      · exact ih first second

theorem Assembled.separate {n result k q i j} (done : Assembled h o n t)
    (node : t.node n = some result) (different : k ≠ q)
    (first : result.own k = some (.fresh (.object i)))
    (second : result.own q = some (.fresh (.object j))) : i ≠ j := by
  obtain ⟨rfl,rows,u,built,rfl⟩ := done
  have reserved := built.frame.2 _ _ (Heap.node_allocate h normalObject)
  rw [Heap.node_setNode reserved] at node
  cases node
  exact built.separate different first second

theorem Assembled.domains {n result} (done : Assembled h o n t)
    (node : t.node n = some result) (k : Key) :
    (result.own k).isSome = true ↔ (o.own k).isSome = true := by
  obtain ⟨obj,found,_,order,_⟩ := done.result
  rw [node] at found
  cases found
  rw [← Object.mem_creationOrder,order,Object.mem_ownKeys]

end JsProof.Test262.DescriptorMirror
