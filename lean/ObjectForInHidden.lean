import ObjectForInExact

/-! ECMA-262 (2025) §14.7.5. A guard that selects a hidden own
property cannot fire. This is independent of the remaining keys,
including properties omitted from a projection of intrinsic objects.
The body for the guarded branch may change the heap or even abort. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.ForIn
open Values (Text)

variable {S : Type} {h t : Heap S} {c : Cursor} {ks : List Text} {k : Text}

def guarded (chosen : Text) (action : Heap S → Option (Heap S)) : Body S :=
  fun name h => if chosen = name then action h else some h

theorem Walk.unselected (w : Walk still h c ks t) (miss : k ∉ ks)
    (action : Heap S → Option (Heap S)) : Walk (guarded k action) h c ks t := by
  induction w with
  | done step => exact .done step
  | skip step _ ih => exact .skip step (ih miss)
  | emit step same _ ih =>
    refine .emit step ?_ (ih (fun mem => miss (.tail _ mem)))
    rw [guarded,ite_eq_right (fun eq => miss (List.mem_cons.mpr (.inl eq)))]
    exact same

theorem Walk.hidden {i : ObjectId} {o : Object} {d : Descriptor}
    (w : Walk still h (start i) ks t)
    (node : h.node i = some o) (own : o.own (.string k) = some d)
    (no : d.enumerable = false) :
    k ∉ ks ∧ ∀ action, Walk (guarded k action) h (start i) ks h := by
  have exactKeys := w.exact i
  have miss : k ∉ ks := by
    intro mem
    have yes := (own_visible node own).mp ((exactKeys.2.2 k).mp mem)
    rw [no] at yes
    cases yes
  exact ⟨miss,fun action => exactKeys.1 ▸ w.unselected miss action⟩

theorem Walk.hidden_result {i : ObjectId} {o : Object} {d : Descriptor} {u : Heap S}
    {keys : List Text} {action : Heap S → Option (Heap S)}
    (w : Walk still h (start i) ks t) (walk : Walk (guarded k action) h (start i) keys u)
    (node : h.node i = some o) (own : o.own (.string k) = some d)
    (no : d.enumerable = false) : keys = ks ∧ u = h :=
  walk.deterministic ((w.hidden node own no).2 action)

end JsProof.Objects.ForIn
