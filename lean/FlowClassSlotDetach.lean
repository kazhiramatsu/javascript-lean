import FlowClassSlotRun
import Test262ArgumentSequence

/-! A successful delete, conversion to accessor or loss of writability
    removes the index from the map. Later assignments cannot write through
    that mapping even if the data property has been re-created in the interim. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArgumentScripts.MapFlow
open Objects DescriptorScripts
open Flow.Linear (effect machine sequence fetch insist emit)
open Flow.Linear.Commands (receipt)
open Flow (Runs)

theorem released {strict helper s m n t tail name}
    (first : Move (step strict helper (focus m) s) m.heap n)
    (gone : ∀ l ∈ m.links, (l.name == name) = true →
      ∀ o, n.heap.node n.id = some o → ¬ WritableAt o l.key)
    (later : Traced strict helper n tail t)
    (rhs : DescriptorScripts.Expr) (h : Store) :
    t.id = m.id ∧ Runs machine (push t.id t.links (.assign name rhs)) h () h := by
  have stepRule := step_iff.mp first
  refine ⟨(trace_iff.mp later).identity.trans stepRule.identity,?_⟩
  refine (permanent later name ?_ rhs h).2
  intro l mem
  cases eq : l.name == name with
  | false => rfl
  | true =>
    obtain ⟨o,here,writable⟩ := stepRule.writable_at mem
    exact False.elim (gone l (stepRule.no_new_links mem) eq o here writable)

theorem absent {o : Object} {k} (none : o.own k = none) : ¬ WritableAt o k := by
  rintro ⟨_,_,_,eq⟩; rw [none] at eq; cases eq

theorem frozen {o : Object} {k v e c} (no : o.own k = some (.data v false e c)) :
    ¬ WritableAt o k := by
  rintro ⟨_,_,_,eq⟩; rw [no] at eq; cases eq

theorem accessor {o : Object} {k g s e c} (no : o.own k = some (.accessor g s e c)) :
    ¬ WritableAt o k := by
  rintro ⟨_,_,_,eq⟩; rw [no] at eq; cases eq

end JsProof.Test262.ArgumentScripts.MapFlow
