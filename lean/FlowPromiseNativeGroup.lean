import FlowPromiseNative
import Test262AsyncPromiseOrderSupply

/-!
The absence of a synchronous result leaves the capability pending.
For empty groups only race follows this path. All other methods pass
their array or aggregate result to the shared native resolver.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.PromiseNative
open PromiseMethod (World Pair Link Head Tag)
open PromiseMethodComposition (Small)
open Flow.Linear (Code effect expansion machine store)
open Flow (Runs)

open AsyncPromiseOrder (Group)

def complete (g : Group) : Option Async.Outcome → Small Unit
  | none => .done ()
  | some result => attempt g.cap result

theorem complete_eq (g : Group) (r : Option Async.Outcome) (s : World) :
    store (complete g r) s = AsyncPromiseOrder.complete g s r := by
  cases r with
  | none => rfl
  | some result => exact attempt_eq g.cap result s

def empty (cap : Pair) (op : AsyncPromiseIter.Op) : Small Unit :=
  .read fun w =>
    let g : Group := ⟨cap,w.nextObject,op,0⟩
    .write {w with nextObject := w.nextObject + 1} (complete g (AsyncPromiseOrder.empty g))

theorem empty_eq (cap : Pair) (op : AsyncPromiseIter.Op) (s : World) :
    let g : Group := ⟨cap,s.nextObject,op,0⟩
    store (empty cap op) s =
      AsyncPromiseOrder.complete g {s with nextObject := s.nextObject + 1}
        (AsyncPromiseOrder.empty g) := by
  exact complete_eq _ _ _

theorem race (cap : Pair) (s : World) :
    Flow.VM.Trace expansion (Flow.VM.start (empty cap .race) s)
      (Flow.VM.start (.done ()) {s with nextObject := s.nextObject + 1}) :=
  Flow.Linear.store_trace.mpr rfl

end JsProof.Test262.PromiseNative
