import FlowAsyncIteratorThenableReject
import Test262AsyncIteratorThenableWrite

/-! After unwrapping an iterator result the VM writes the admitted
object, gets a final iterator result if required, then sets the array
length and checks the result for a then method. -/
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

def unwrap (id : Nat) (out : Async.Outcome) : Command :=
  .read fun s => require (s.active = some id) <|
    match out with
    | .fulfilled (.object 0) => FromSyncComposition.drive id (.item .saved false) []
    | .rejected (.testError 0) => reject id .testError
    | .rejected (.scalar .undef) => reject id .undef
    | _ => .blocked "unexpected adapter value"

theorem unwrap_eq (s : World) (id : Nat) (out : Async.Outcome) :
    store (unwrap id out) s = AsyncIteratorThenable.unwrap s id out := by
  unfold unwrap AsyncIteratorThenable.unwrap
  rw [store_read,store_require]
  apply continue_eq; intro
  cases out with
  | fulfilled v =>
    cases v with
    | object i =>
      cases i with
      | zero => exact FromSyncComposition.drive_eq _ _ _ _
      | succ => rfl
    | _ => rfl
  | rejected e =>
    cases e with
    | testError i =>
      cases i with
      | zero => exact reject_eq _ _ _
      | succ => rfl
    | scalar d =>
      cases d with
      | undef => exact reject_eq _ _ _
      | _ => rfl
    | _ => rfl

def finish (dst : Nat) (a : Active) : Command :=
  fetch (ArrayFrom.arrayLength a.heap a.target 1) fun
    | (.normal (),h) => fetch (Indexed.read h a.target thenKey) fun
      | .primitive .undef => .read fun s =>
        .write (AsyncIteratorThenable.store s {a with heap := h}) (settle dst delivered)
      | _ => .blocked "unexpected then"
    | _ => .blocked "cannot set length"

theorem finish_eq (s : World) (dst : Nat) (a : Active) :
    store (finish dst a) s = AsyncIteratorThenable.finish s dst a := by
  rw [finish,AsyncIteratorThenable.finish]
  apply store_lookup; rintro ⟨ans,h⟩
  cases ans with
  | normal =>
    dsimp only
    apply store_lookup; intro v
    cases v with
    | primitive d =>
      cases d with
      | undef => exact FromSyncComposition.settle_eq _ _ _
      | _ => rfl
    | _ => rfl
  | _ => rfl

def finalStep (dst : Nat) (a : Active) : Command :=
  match a.route with
  | .element _ => finish dst a
  | .iterator i fn =>
    fetch (AsyncIteratorCopy.nextSync a.heap i fn []) fun
      | (true,x,h) => .read fun s =>
        .write (AsyncIteratorThenable.store s {a with heap := h}) <|
          FromSyncComposition.submitTo AsyncIteratorCopy.request
            (AsyncIteratorCopy.plan x true) dst (.step .finish)
      | _ => .blocked "extra item"
  | .generated _ => .blocked "unexpected generator completion"

theorem finalStep_eq (s : World) (dst : Nat) (a : Active) :
    store (finalStep dst a) s = last s dst a := by
  rw [finalStep,last]
  cases a.route with
  | element => exact finish_eq _ _ _
  | generated => rfl
  | iterator =>
    dsimp only
    apply store_lookup; rintro ⟨b,x,h⟩
    cases b with
    | true => exact FromSyncComposition.submitTo_eq _ _ _ _ _
    | false => rfl

def write (dst : Nat) (a : Active) (v : Async.Value) : Command :=
  insist (decide (v = expected)) <|
    fetch (ArrayFrom.arrayDefine a.heap a.target 0 (.object expectedObject)) fun
      | (.normal (),h) => finalStep dst {a with heap := h}
      | _ => .blocked "cannot create element"

theorem write_eq (s : World) (dst : Nat) (a : Active) (v : Async.Value) :
    store (write dst a v) s = AsyncIteratorThenable.write s dst a v := by
  rw [write,store_test,AsyncIteratorThenable.write]
  apply continue_eq; intro
  apply store_lookup; rintro ⟨ans,h⟩
  cases ans with
  | normal => exact finalStep_eq _ _ _
  | _ => rfl

end JsProof.Test262.AsyncIteratorThenableComposition
