import ObjectBounds
import ObjectEffects

/- A committed ordinary data write preserves prototype topology, and
   unrelated descriptor searches return the same owner and descriptor.
   A later getter can still observe the changed heap. -/
set_option backward.match.sparseCases false

namespace JsProof.Objects

variable {S : Type} {h after : Heap S} {key q : Key} {value receiver : Value}
  {i j : ObjectId} {o : Object} {fuel : Nat} {hit : Option Found}

theorem Commit.forward (step : Commit h key value receiver after) (found : h.node i = some o) :
    ∃ n, after.node i = some n ∧ n.prototype = o.prototype ∧
      (∀ k, k ≠ key → n.own k = o.own k) := by
  obtain ⟨j,old,d,_,before,_,rfl⟩ := step
  by_cases same : i = j
  · subst i
    have eq := Option.some.inj (before.symm.trans found)
    subst o
    exact ⟨_,Heap.node_setNode before _,rfl,fun _ ne => old.own_put_other ne d⟩
  · exact ⟨o,(h.node_setNode_other same _).trans found,rfl,fun _ _ => rfl⟩

theorem Commit.backward (step : Commit h key value receiver after) (found : after.node i = some o) :
    ∃ n, h.node i = some n ∧ o.prototype = n.prototype := by
  obtain ⟨j,old,d,_,before,_,rfl⟩ := step
  by_cases same : i = j
  · subst i
    rw [Heap.node_setNode before] at found
    cases found
    exact ⟨_,before,rfl⟩
  · rw [h.node_setNode_other same] at found
    exact ⟨_,found,rfl⟩

theorem Commit.search (step : Commit h key value receiver after) (ne : q ≠ key)
    (prior : Search h i q fuel hit) : Search after i q fuel hit := by
  induction prior with
  | own node own =>
    obtain ⟨n,next,_,rest⟩ := step.forward node
    exact .own next ((rest _ ne).trans own)
  | missing node own last =>
    obtain ⟨n,next,proto,rest⟩ := step.forward node
    exact .missing next ((rest _ ne).trans own) (proto.trans last)
  | parent node own parent _ ih =>
    obtain ⟨n,next,proto,rest⟩ := step.forward node
    exact .parent next ((rest _ ne).trans own) (proto.trans parent) (ih ne)

theorem Commit.linked (step : Commit h key value receiver after) (linked : h.Linked) :
    after.Linked := by
  intro i o node
  obtain ⟨n,before,proto⟩ := step.backward node
  rw [proto]
  have valid := linked _ _ before
  cases parent : n.prototype with
  | none => trivial
  | some j =>
    rw [parent] at valid
    obtain ⟨_,hit⟩ := valid
    obtain ⟨_,next,_,_⟩ := step.forward hit
    exact ⟨_,next⟩

theorem Commit.reach (step : Commit h key value receiver after) (path : Reach after i j) :
    Reach h i j := by
  induction path with
  | edge node parent =>
    obtain ⟨_,before,proto⟩ := step.backward node
    exact .edge before (proto.symm.trans parent)
  | step node parent _ ih =>
    obtain ⟨_,before,proto⟩ := step.backward node
    exact .step before (proto.symm.trans parent) ih

theorem Commit.acyclic (step : Commit h key value receiver after) (acyclic : h.Acyclic) :
    after.Acyclic := fun id cycle => acyclic id (step.reach cycle)

-- This read is on the receiver, which can differ from the lookup target.
theorem Commit.read_back (step : Commit h key value (.object i) after)
    (call : Calls S) (this : Value) (fuel : Nat) :
    get call after i key this (fuel+1) = some (.normal value,after) := by
  obtain ⟨_,_,_,_,_,_,same,_,found,own,_⟩ := step.frame
  cases same
  exact get_iff.mp ⟨_,.own found own,.data⟩

end JsProof.Objects
