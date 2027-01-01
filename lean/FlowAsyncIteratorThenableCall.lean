import FlowAsyncIteratorThenableQueue

/-! A thenable job performs the receiver, method and callback-pair
checks. A thrown value uses the supplied reject capability. Resolution
of the expected object separately verifies its then property. -/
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

def resolveObject (a : Active) (k : Command) : Command :=
  fetch (Indexed.read a.heap expectedObject thenKey) fun
    | .primitive .undef => k
    | _ => .blocked "recursive thenable"

theorem resolveObject_eq (a : Active) (k : Command) (s : World) :
    store (resolveObject a k) s = (do
      let .primitive .undef ← Indexed.read a.heap expectedObject thenKey | none
      store k s) := by
  rw [resolveObject,store_fetch]
  apply continue_eq; intro v
  cases v with
  | primitive d => cases d <;> rfl
  | _ => rfl

def execute (a : Active) (id : Nat) (body : Body) : Command :=
  match body.act id with
  | .abrupt v => settle id (.rejected v)
  | .called (.reject i) v => settle i (.rejected v)
  | .called (.resolve i) v => resolveObject a (settle i (.fulfilled v))

theorem execute_eq (s : World) (a : Active) (id : Nat) (body : Body) :
    store (execute a id body) s = action s a id body := by
  cases body with
  | resolve =>
    dsimp only [execute,action,Body.act]
    rw [resolveObject_eq]
    apply continue_eq; intro v
    cases v with
    | primitive d =>
      cases d with
      | undef => exact FromSyncComposition.settle_eq _ _ _
      | _ => rfl
    | _ => rfl
  | _ => exact FromSyncComposition.settle_eq _ _ _

def fire (id fn : Nat) (receiver : V) (args : List Callback) (body : Body) : Command :=
  insist (decide (fn = thenMethod ∧ receiver = .object actor ∧ args = pair id)) <|
    .read fun s => fetch s.extra.state.current fun a =>
      .write (triggered s a) (execute a id body)

theorem fire_eq (s : World) (id fn : Nat) (receiver : V) (args : List Callback) (body : Body) :
    store (fire id fn receiver args body) s = invoke s id fn receiver args body := by
  rw [fire,store_test,store_read,store_fetch,invoke]
  apply continue_eq; intro
  cases s.extra.state.current with
  | none => rfl
  | some => exact execute_eq _ _ _ _

theorem invoked {s t : World} {id : Nat} {ks} {body : Body}
    (pending : s.tasks.lookup id = some (.pending ks))
    (run : Flow.Runs Flow.Linear.machine
      (fire id thenMethod (.object actor) (pair id) body) s () t) :
    ∃ a, s.extra.state.current = some a ∧ t.extra = (triggered s a).extra ∧
      t.tasks.lookup id = some (.settled body.result) ∧
      t.tasks.queue = s.tasks.queue ++ Async.jobs ks body.result ∧
      t.extra.state.invoked = s.extra.state.invoked + 1 :=
  AsyncIteratorThenable.invoked pending
    ((fire_eq _ _ _ _ _ _).symm.trans (Flow.Linear.store_iff.mp run))

end JsProof.Test262.AsyncIteratorThenableComposition
