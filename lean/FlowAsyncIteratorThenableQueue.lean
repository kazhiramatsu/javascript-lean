import FlowAsyncFromResult
import Test262AsyncIteratorThenableAssimilateLaws

/-! Thenable assimilation separates reading then, creating the result
promise and queuing a job. A scalar takes a direct settlement path.
A method fetch alone cannot run a user callback. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorThenableComposition
open AsyncIteratorThenable hiding store
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Objects Iteration
open GeneratorMeta (V)
open AsyncFromSync (Payload)
open Assign (lengthKey indexKey)
open IteratorCells.Id (source)
open Assignment.Closing (returnKey)

abbrev Plan := Flow.Linear.Code World
abbrev Command := Plan Unit

def register (body : Body) : Plan Nat :=
  allocate.bind fun id => .read fun u =>
    let t := replace u {u.extra.state with fetched := u.extra.state.fetched + 1}
    .write t (.write {t with tasks := {t.tasks with queue := t.tasks.queue ++ [job id body]}}
      (.done id))

def prepare (a : Active) : V → Plan Nat
  | .object i =>
    insist (decide (i = actor)) <|
      fetch (Indexed.read a.heap i thenKey) fun
      | .object fn => insist (decide (fn = thenMethod))
          (fetch a.request.source.behavior register)
      | _ => .blocked "missing then method"
  | _ => .blocked "expected object"

theorem prepare_eq (s : World) (a : Active) (v : V) :
    effect (prepare a v) s = enqueue s a v := by
  cases v with
  | object i =>
    rw [prepare,Flow.Linear.test,enqueue]
    apply continue_eq; intro
    rw [Flow.Linear.lookup]
    apply continue_eq; intro fn
    cases fn with
    | object n =>
      dsimp only
      rw [Flow.Linear.test]
      apply continue_eq; intro
      rw [Flow.Linear.lookup]
      apply continue_eq; intro
      rw [register,sequence,FromSyncComposition.allocate_eq]
      rfl
    | _ => rfl
  | _ => rfl

theorem delayed {s t : World} {a : Active} {x : V} {id : Nat}
    (run : Flow.Runs Flow.Linear.machine (prepare a x) s id t) :
    ∃ b, a.request.source.behavior = some b ∧
      x = .object actor ∧ Indexed.read a.heap actor thenKey = some (.object thenMethod) ∧
      id = s.tasks.fresh ∧ t.tasks.lookup id = some (.pending []) ∧
      t.tasks.queue = s.tasks.queue ++ [job id b] ∧
      t.extra.state.current = s.extra.state.current ∧
      t.extra.state.fetched = s.extra.state.fetched+1 ∧
      t.extra.state.invoked = s.extra.state.invoked ∧ t.extra.state.counter = s.extra.state.counter :=
  AsyncIteratorThenable.delayed ((prepare_eq _ _ _).symm.trans (Flow.Linear.runs_iff.mp run))

def resolve (a : Active) : V → Plan Nat
  | .primitive d => FromSyncComposition.result (.fulfilled (.scalar d))
  | x => prepare a x

theorem resolve_eq (s : World) (a : Active) (v : V) :
    effect (resolve a v) s = wrap s a v := by
  cases v with
  | primitive => exact FromSyncComposition.result_eq _ _
  | _ => dsimp only [resolve,wrap]; exact prepare_eq _ _ _

end JsProof.Test262.AsyncIteratorThenableComposition
