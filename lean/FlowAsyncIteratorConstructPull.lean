import FlowAsyncIteratorConstructClose
import Test262AsyncIteratorConstructLoop

/-! A named asynchronous source delivers the iterator result object,
whereas the synchronous adapter reads both fields during the request.
The next pull or the close receives the heap left by DefineProperty. -/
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

def send (dst k : Nat) (x : AsyncIteratorCopy.Item) (done : Bool) : Action :=
  submit dst (.answer k) request (AsyncIteratorCopy.plan x done)

theorem send_eq (s : World) (dst k : Nat) (x : AsyncIteratorCopy.Item) (done : Bool) :
    store (send dst k x done) s = sync s dst k x done :=
  submit_eq _ _ _ _ _

def pull (a : Active) (dst k : Nat) : Action :=
  match a.path with
  | .ordinary (.indexed i n) ps =>
    if k < n then
      fetch (Indexed.read a.heap i (indexKey k)) fun x =>
        fetch (AsyncIteratorCopy.convert ps x) fun item =>
          ready dst (.element k) (.fulfilled item.value.value)
    else finish a dst k
  | .ordinary (.sync i fn) ps =>
    insist (decide (k < ArraySearch.limit)) <|
      fetch (AsyncIteratorCopy.nextSync a.heap i fn ps) fun (done,x,h) =>
        .read fun s => .write (active s a h) (send dst k x done)
  | .named isAsync n =>
    fetch (advance a.heap k n) fun (id,h) =>
      .read fun s => .write (active s a h) <|
        if isAsync then ready dst (.promise k id) (AsyncIteratorClose.result id)
        else fetch (fromResult h id) fun (done,item) => send dst k item done

theorem pull_eq (s : World) (a : Active) (dst k : Nat) :
    store (pull a dst k) s = AsyncIteratorConstruct.pull s a dst k := by
  rw [pull,AsyncIteratorConstruct.pull]
  cases a.path with
  | ordinary route =>
    cases route with
    | indexed i n =>
      dsimp only
      by_cases lt : k < n
      · rw [ite_eq_left lt,ite_eq_left lt]
        apply store_lookup; intro
        apply store_lookup; intro
        exact ready_eq _ _ _ _
      · rw [ite_eq_right lt,ite_eq_right lt]
        exact finish_eq _ _ _ _
    | sync =>
      dsimp only
      rw [store_test]
      apply continue_eq; intro
      apply store_lookup; rintro ⟨done,x,h⟩
      exact send_eq _ _ _ _ _
  | named b =>
    dsimp only
    apply store_lookup; rintro ⟨id,h⟩
    rw [store_read,store_write]
    dsimp only
    cases b with
    | true => exact ready_eq _ _ _ _
    | false =>
      rw [ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true]
      apply store_lookup; rintro ⟨done,x⟩
      exact send_eq _ _ _ _ _

def write (a : Active) (dst k : Nat) (v : V) : Action :=
  fetch (a.builder.define a.heap a.target k v) fun (status,h) => .read fun s =>
    .write (active s a h) <| match status with
    | .normal () => pull {a with heap := h} dst (k+1)
    | .typeError => close {a with heap := h} dst
    | _ => .blocked "unsupported define error"

theorem write_eq (s : World) (a : Active) (dst k : Nat) (v : V) :
    store (write a dst k v) s = AsyncIteratorConstruct.write s a dst k v := by
  rw [write,AsyncIteratorConstruct.write]
  apply store_lookup; rintro ⟨status,h⟩
  cases status with
  | normal => exact pull_eq _ _ _ _
  | typeError => exact close_eq _ _ _
  | _ => rfl

theorem closes_on_denial {s : World} {a : Active} {dst k v h}
    (bad : a.builder.define a.heap a.target k v = some (.typeError,h)) :
    store (write a dst k v) s = store (close {a with heap := h} dst) (active s a h) := by
  rw [write_eq,close_eq,closes_on_failure bad]

theorem no_final_close {s t : World} {a : Active} {dst k}
    (run : Flow.Runs Flow.Linear.machine (finish a dst k) s () t) :
    t.extra.state.closes = s.extra.state.closes ∧
    ∃ h, t.extra.state.current = some {a with heap := h,exhausted := true} :=
  unchanged ((finish_eq _ _ _ _).symm.trans (Flow.Linear.store_iff.mp run))

end JsProof.Test262.AsyncIteratorConstructComposition
