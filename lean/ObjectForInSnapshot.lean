import ObjectForInTotal

/-!
A property added to the actual root during the body is absent
from its existing snapshot. The proof couples the unmodified traversal
and the same traversal after one insertion, step for step. A change to
a prototype object has no such general guarantee under §14.7.5.9.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.ForIn
open JsProof.Values (Text)

variable {S : Type} {h t : Heap S} {root : ObjectId} {k q : Text} {o : Object}
  {c next : Cursor} {ks : List Text}

def added (h : Heap S) (root : ObjectId) (o : Object) (k : Text) (d : Descriptor) :=
  h.setNode root (o.put (.string k) d)

/-- While positioned on this owner, the list must already be frozen
without the added name. After moving up, this object can no longer be
reached. It is still possible for its prototype to emit the same name. -/
def Shield (h : Heap S) (root : ObjectId) (k : Text) (c : Cursor) :=
  ∀ i, c.base = some i → ¬ Reach h i root ∧
    (i = root → ∃ todo, c.todo = some todo ∧ k ∉ todo)

theorem Shield.tail (ok : Shield h root k c) {i} (id : c.base = some i)
    (list : c.keys o = q :: ks) (seen : List Text) :
    Shield h root k {c with seen := seen,todo := some ks} := by
  intro j whereNow
  have same := Option.some.inj (id.symm.trans whereNow)
  subst j
  obtain ⟨away,known⟩ := ok i id
  refine ⟨away,fun atRoot => ?_⟩
  obtain ⟨todo,loaded,absent⟩ := known atRoot
  rw [Cursor.keys,loaded] at list
  change todo = _ at list
  subst todo
  exact ⟨ks,rfl,fun mem => absent (.tail _ mem)⟩

theorem Shield.skip (ok : Shield h root k c) (s : Step h c (.skip next)) :
    Shield h root k next := by
  cases s with
  | parent id node _ =>
    intro j link
    have no := (ok _ id).1
    refine ⟨fun path => no (.step node link path),?_⟩
    intro eq
    subst j
    exact False.elim (no (.edge node link))
  | visited id _ keys _ => exact ok.tail id keys _
  | removed id _ keys _ _ => exact ok.tail id keys _
  | hidden id _ keys _ _ _ => exact ok.tail id keys _

theorem Shield.emit (ok : Shield h root k c) (s : Step h c (.emit q next)) :
    Shield h root k next := by
  cases s with
  | visible id _ keys _ _ _ => exact ok.tail id keys _

theorem choose_put (c : Cursor) (d : Descriptor) (fresh : k ∉ ks) :
    choose c (o.put (.string k) d) ks = choose c o ks := by
  cases ks with
  | nil => rfl
  | cons name rest =>
    have diff : Key.string name ≠ Key.string k :=
      fun eq => fresh (List.mem_cons.mpr (.inl (Key.string.inj eq).symm))
    rw [choose,choose,Object.own_put_other o diff d]

theorem Shield.agree (ok : Shield h root k c) (node : h.node root = some o) (d : Descriptor) :
    step (added h root o k d) c = step h c := by
  cases id : c.base with
  | none => rw [step,step,id]
  | some i =>
    by_cases here : i = root
    · subst i
      obtain ⟨todo,snapshot,fresh⟩ := (ok root id).2 rfl
      rw [added,step_ready id (Heap.node_setNode node _),step_ready id node]
      rw [Cursor.keys,Cursor.keys,snapshot]
      exact congrArg some (choose_put c d fresh)
    · rw [step,step,id]
      dsimp only [added]
      rw [Heap.node_setNode_other h here]

theorem Walk.retain (w : Walk still h c ks t)
    (ok : Shield h root k c) (node : h.node root = some o) (d : Descriptor) :
    Walk still (added h root o k d) c ks (added t root o k d) := by
  induction w with
  | done stop =>
    exact .done (step_iff.mp ((ok.agree node d).trans stop.run))
  | skip first _ ih =>
    exact .skip (step_iff.mp ((ok.agree node d).trans first.run)) (ih (ok.skip first) node)
  | emit first update _ ih =>
    cases update
    exact .emit (step_iff.mp ((ok.agree node d).trans first.run)) rfl
      (ih (ok.emit first) node)

end JsProof.Objects.ForIn
