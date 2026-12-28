import Test262TryForInLaws
import Test262LetLineRule

/-!
A labelled break at the first emitted key never executes a later body. The inner loop supplies its preceding value only to an empty slot. The outer label consumes the target without changing the successor state.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.LabelBreak
open Objects.ForIn (Walk still)
open TryForIn (Visit Body complete visit_iff)
open GeneratorMeta (repack)

variable {S H V : Type} {h u : Objects.Heap H} {b : Body S V}
  {c k ks} {s t : S} {v : V} {slot : Option V} {name : String}

theorem first (full : Walk still h c (k::ks) u)
    (cut : b k s = some (.stop (some name) slot,t)) :
    Visit h b c v s ⟨[k],.stop (some name) (some (slot.getD v)),t⟩ := by
  apply (visit_iff full).mp
  rw [complete]
  refine repack cut ?_
  cases slot <;> rfl

theorem no_later (full : Walk still h c (k::ks) u)
    (cut : b k s = some (.stop (some name) slot,t))
    (run : Visit h b c v s out) :
    out.keys = [k] ∧ out.outcome = (.stop (some name) (some (slot.getD v)),t) ∧
    TryFlow.ClosedLabel name out.outcome.1 (.normal (some (slot.getD v))) := by
  cases (first full cut).deterministic full run
  exact ⟨rfl,rfl,.accepted⟩

def loop (b : Body S V) (xs : List Values.Text) (v : V) :
    TryFlow.LabelledAction S V := fun _ s => do
  let out ← complete b xs v s
  pure out.outcome

theorem labelled (full : Walk still h c (k::ks) u)
    (cut : b k s = some (.stop (some name) slot,t)) (labels : List String) :
    TryFlow.withLabel name (loop b (k::ks) v) labels s =
      some (.normal (some (slot.getD v)),t) :=
  TryFlow.break_closed (GeneratorMeta.repack ((visit_iff full).mpr (first full cut)) rfl)

end JsProof.Test262.LabelBreak
