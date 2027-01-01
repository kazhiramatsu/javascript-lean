import FlowAsyncFromChain

/-! Both native results and adapter results can feed a continuation
identified by the destination promise. The subscription follows the
production of the result and uses its fresh source identifier. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.FromSyncComposition
open AsyncFromSync (Machine Message Job Request Event Wait Step)
open Flow.Linear (Code effect store fetch insist sequence store_bind store_then store_fetch
  store_read store_write store_test update_eq modify_eq)
variable {K S : Type}

def settledOn (r : Async.Outcome) (dst : Nat) (k : K) : Command K S :=
  allocate.bind fun id => (settle id r).bind fun _ => on id dst k

theorem settledOn_eq (s : Machine K S) (r : Async.Outcome) (dst : Nat) (k : K) :
    store (settledOn r dst k) s = (do
      let id := s.tasks.fresh
      let t := {s with tasks := s.tasks.alloc}
      let u ← t.settle id r
      let tasks ← u.tasks.subscribe id (.client id dst k)
      return {u with tasks}) := by
  rw [settledOn,store_bind,allocate_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [store_then,settle_eq]
  generalize Machine.settle _ _ _ = advanced
  cases advanced with
  | none => rfl
  | some => exact on_eq _ _ _ _

def submitTo (q : Request) (step : Step) (dst : Nat) (k : K) : Command K S :=
  (submit q step).bind fun id => on id dst k

theorem submitTo_eq (s : Machine K S) (q : Request) (step : Step) (dst : Nat) (k : K) :
    store (submitTo q step dst k) s = (do
      let (id,t) ← s.submit q step
      let tasks ← t.tasks.subscribe id (.client id dst k)
      return {t with tasks}) := by
  rw [submitTo,store_bind,submit_eq]
  cases s.submit q step with
  | none => rfl
  | some => exact on_eq _ _ _ _

end JsProof.Test262.FromSyncComposition
