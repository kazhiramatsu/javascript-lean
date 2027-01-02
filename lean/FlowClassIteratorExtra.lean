import FlowClassIteratorPadding

/-! For any heap the old allocation predicate permits a different
    return identity, or even the same identity with a different heap.
    These are witnesses about Created, not about native iterator behavior. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Flow.ResultAllocation
open Objects
variable {S Q R : Type} {h u t : Heap S} {i : ObjectId} {o : Object}

open IteratorResult (Created)
open Linear (machine)

theorem extra_id (h : Heap S) (proto v done) (pad : Object) :
    ∃ i t, Created h proto v done i t ∧
      Runs machine (make {before := [pad]} proto v done) h i t ∧
      i ≠ (IteratorResult.create h proto v done).1 := by
  refine ⟨_,_,created {before := [pad]} h proto v done,make_iff.mpr rfl,?_⟩
  change (h.nodes ++ [pad]).length ≠ h.nodes.length
  rw [List.length_append]
  exact Nat.succ_ne_self _

theorem extra_heap (h : Heap S) (proto v done) (pad : Object) :
    let i := (IteratorResult.create h proto v done).1
    ∃ t, Created h proto v done i t ∧
      Runs machine (make {after := [pad]} proto v done) h i t ∧
      ¬ Runs machine (make {} proto v done) h i t := by
  let p : Padding := {after := [pad]}
  let o := IteratorResult.object proto v done
  let r := place p h o
  have same : r.1 = (IteratorResult.create h proto v done).1 := by
    change (h.nodes ++ []).length = h.nodes.length
    rw [List.append_nil]
  refine ⟨r.2,?_,?_,?_⟩
  · rw [← same]
    exact created p h proto v done
  · rw [← same]
    exact make_iff.mpr rfl
  intro ran
  have eq := congrArg (fun z : ObjectId × Heap S => z.2.nodes.length) (exact_iff.mp ran)
  change (h.nodes ++ [o]).length = ((h.nodes ++ [] ++ [o]) ++ [pad]).length at eq
  simp only [List.append_nil,List.length_append] at eq
  exact Nat.succ_ne_self _ eq.symm

end JsProof.Flow.ResultAllocation
