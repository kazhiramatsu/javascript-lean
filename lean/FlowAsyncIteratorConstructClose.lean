import FlowAsyncIteratorConstructFinish

/-! Rejection after an element write closes an active iterator but
leaves an indexed input alone. A terminal length error cannot close an
already exhausted iterator. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorConstructComposition
open AsyncIteratorConstruct hiding store settle
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)
open GeneratorMeta (V)
open AsyncIteratorCopy (request)
open Keyed.Constructor (doneKey valueKey)
open Assignment.Closing (returnKey)
open GeneratorMeta (key)

def returnTo (a : Active) (dst : Nat) (isAsync : Bool) : Action :=
  fetch (Indexed.read a.heap source returnKey) fun
  | .object fn =>
    require (fn = AsyncIteratorClose.returning) <|
      let (i,h) := a.heap.allocate AsyncIteratorClose.doneObject
      .read fun s => .write (AsyncIteratorConstruct.store s {a with heap := h,returned := true}) <|
        if isAsync then ready dst .closed (AsyncIteratorClose.result i)
        else fetch (AsyncIteratorClose.readReturn h i) fun m =>
          submit dst .closed AsyncIteratorClose.leaveRequest (AsyncIteratorClose.leaving m)
  | _ => .blocked "expected callable return"

theorem returnTo_eq (s : World) (a : Active) (dst : Nat) (isAsync : Bool) :
    store (returnTo a dst isAsync) s = namedClose s a dst isAsync := by
  rw [returnTo,namedClose]
  apply store_lookup; intro v
  cases v with
  | object =>
    dsimp only
    rw [store_require]
    apply continue_eq; intro
    rw [store_read,store_write]
    cases isAsync with
    | true => exact ready_eq _ _ _ _
    | false =>
      rw [ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true]
      apply store_lookup; intro
      exact submit_eq _ _ _ _ _
  | _ => rfl

def close (a : Active) (dst : Nat) : Action :=
  insist (!a.exhausted) <| .read fun s =>
    let t := changeState s {s.extra.state with closes := s.extra.state.closes + 1}
    match a.path with
    | .ordinary (.indexed ..) _ => publish dst (failed dst)
    | .ordinary (.sync i _) _ =>
      fetch (Indexed.read a.heap i returnKey) fun
      | .primitive .undef =>
        .write t (submit dst .closed AsyncIteratorClose.leaveRequest
          (AsyncIteratorClose.leaving .absent))
      | _ => .blocked "unexpected return"
    | .named isAsync _ => .write t (returnTo a dst isAsync)

theorem close_eq (s : World) (a : Active) (dst : Nat) :
    store (close a dst) s = AsyncIteratorConstruct.close s a dst := by
  rw [close,store_test,store_read,AsyncIteratorConstruct.close]
  apply continue_eq; intro
  dsimp only
  cases a.path with
  | named => exact returnTo_eq _ _ _ _
  | ordinary route =>
    cases route with
    | indexed => exact publish_eq _ _ _
    | sync =>
      dsimp only
      apply store_lookup; intro v
      cases v with
      | primitive d =>
        cases d with
        | undef => exact submit_eq _ _ _ _ _
        | _ => rfl
      | _ => rfl

theorem exhausted {a : Active} (s : World) (dst : Nat) (ended : a.exhausted = true) :
    store (close a dst) s = none := by
  rw [close,store_test,ended]; rfl

end JsProof.Test262.AsyncIteratorConstructComposition
