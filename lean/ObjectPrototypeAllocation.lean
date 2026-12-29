import ObjectBounds

/-!
Ordinary allocation preserves the entire prototype graph whenever the
chosen parent is null or an existing object. No ordering of the old
objects is required. In particular the proof applies after a legal
prototype change that points at an object with a larger identity.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects
variable {S : Type} {h : Heap S} {i j : ObjectId} {o n : Object}

theorem Heap.allocation_node (hit : (h.allocate n).2.node i = some o) :
    h.node i = some o ∨ o = n := by
  suffices ∀ (ns : List Object) (k : ObjectId),
      ((⟨ns,h.extra⟩ : Heap S).allocate n).2.node k = some o →
      (⟨ns,h.extra⟩ : Heap S).node k = some o ∨ o = n from this h.nodes i hit
  intro ns
  induction ns with
  | nil =>
    intro k found
    cases k with
    | zero => exact .inr (Option.some.inj found).symm
    | succ _ => cases found
  | cons a ns ih =>
    intro k found
    cases k with
    | zero => exact .inl found
    | succ k => exact ih k found

theorem Heap.Valid.after {parent : Option ObjectId} (known : h.Valid parent) (n : Object) :
    (h.allocate n).2.Valid parent := by
  cases parent with
  | none => trivial
  | some i =>
    obtain ⟨o,hit⟩ := known
    exact ⟨o,Heap.allocate_preserves hit n⟩

theorem Heap.allocated_parent (old : h.Linked) (parent : h.Valid n.prototype)
    (hit : (h.allocate n).2.node i = some o) : h.Valid o.prototype := by
  rcases allocation_node hit with seen | rfl
  · exact old _ _ seen
  · exact parent

theorem Heap.Linked.allocate (old : h.Linked) (parent : h.Valid n.prototype) :
    (h.allocate n).2.Linked :=
  fun _ _ hit => (Heap.allocated_parent old parent hit).after n

theorem Reach.old_target (old : h.Linked) (parent : h.Valid n.prototype)
    (path : Reach (h.allocate n).2 i j) : h.Valid (some j) := by
  induction path with
  | edge node e => rw [← e]; exact Heap.allocated_parent old parent node
  | step _ _ _ ih => exact ih

theorem Reach.before (old : h.Linked)
    (path : Reach (h.allocate n).2 i j) (start : h.Valid (some i)) : Reach h i j := by
  induction path with
  | edge node e =>
    obtain ⟨o,hit⟩ := start
    cases Option.some.inj ((Heap.allocate_preserves hit n).symm.trans node)
    exact .edge hit e
  | step node e _ ih =>
    obtain ⟨o,hit⟩ := start
    cases Option.some.inj ((Heap.allocate_preserves hit n).symm.trans node)
    exact .step hit e (ih (by rw [← e]; exact old _ _ hit))

theorem Heap.Acyclic.allocate (acyclic : h.Acyclic) (old : h.Linked)
    (parent : h.Valid n.prototype) : (h.allocate n).2.Acyclic :=
  fun i loop => acyclic i (loop.before old (loop.old_target old parent))

end JsProof.Objects
