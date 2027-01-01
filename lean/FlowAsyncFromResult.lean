import FlowAsyncFromAwait
import FlowLinearOptional

/-! Publish an outcome to a fresh capability and return the identifier.
This path has no reaction yet. Publishing a result and then subscribing
to it agrees with the dedicated settled-result operation. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FromSyncComposition
open AsyncFromSync (Machine Message Job Request Event Wait Step)
open Flow.Linear (Code effect store fetch insist sequence store_bind store_then store_fetch
  store_read store_write store_test update_eq modify_eq)
variable {K S : Type}

def result (r : Async.Outcome) : Plan K S Nat :=
  allocate.bind fun id => (settle id r).bind fun _ => .done id

theorem result_eq (s : Machine K S) (r : Async.Outcome) :
    effect (result r) s = (do
      let id := s.tasks.fresh
      let t := {s with tasks := s.tasks.alloc}
      return (id,← t.settle id r)) := by
  rw [result,sequence,allocate_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [Flow.Linear.resume,settle_eq]
  rfl

theorem result_on (s : Machine K S) (r : Async.Outcome) (dst : Nat) (k : K) :
    store ((result r).bind fun id => on id dst k) s = store (settledOn r dst k) s := by
  rw [store_bind,result_eq,settledOn_eq]
  dsimp only
  generalize Machine.settle _ _ _ = published
  cases published with
  | none => rfl
  | some => exact on_eq _ _ _ _

end JsProof.Test262.FromSyncComposition
