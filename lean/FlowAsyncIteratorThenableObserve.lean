import FlowAsyncIteratorThenableResume
import Test262AsyncIteratorThenableObserve

/-! Observe the length and first element in order. In the cleanup
variant the rejection payload is checked against undefined and passed
on to the completion callback as one argument. -/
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

def checkCount (s : World) (dst : Nat) (check : Check) : Command :=
  let finish := Flow.Plan.write (approved s) (settle dst unit)
  match check with
  | .count k => require (s.extra.state.counter = k) finish
  | .identity => finish
  | _ => .blocked "unexpected comparison"

theorem count_eq (s : World) (dst : Nat) (check : Check) :
    store (checkCount s dst check) s = (do
      match check with
      | .count k => guard (s.extra.state.counter = k)
      | .identity => pure ()
      | _ => none
      (approved s).settle dst unit) := by
  cases check with
  | count =>
    dsimp only [checkCount]
    rw [store_require,store_write,FromSyncComposition.settle_eq]
  | identity => exact FromSyncComposition.settle_eq _ _ _
  | _ => rfl

def compare (dst : Nat) (check : Check) (out : Async.Outcome) : Command :=
  require (out = delivered) <| .read fun s => fetch s.extra.state.current fun a =>
    fetch (Indexed.read a.heap a.target lengthKey) fun
      | .primitive (.number n) => require (n = Values.Number.ofNat 1) <|
        fetch (Indexed.read a.heap a.target (indexKey 0)) fun
          | .object obj => require (obj = expectedObject) (checkCount s dst check)
          | _ => .blocked "expected object"
      | _ => .blocked "expected a length"

theorem compare_eq (s : World) (dst : Nat) (check : Check) (out : Async.Outcome) :
    store (compare dst check out) s = observe s dst check out := by
  unfold compare observe
  rw [store_require,store_read]
  apply continue_eq; intro
  apply store_lookup; intro a
  apply store_lookup; intro v
  cases v with
  | primitive d =>
    cases d with
    | number n =>
      dsimp only
      rw [store_require]
      apply continue_eq; intro
      apply store_lookup; intro x
      cases x with
      | object =>
        dsimp only
        rw [store_require,count_eq]
        cases check <;> rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

def cleanup (dst n : Nat) (out : Async.Outcome) : Command :=
  insist (decide (out = emptyThrow)) <| .read fun s => fetch s.extra.state.current fun a =>
    match a.route with
    | .generated gen =>
      insist (decide (Producer.count gen = some (ArrayFrom.index n)))
        (.write (approved s) (settle dst out))
    | _ => .blocked "expected generator"

theorem cleanup_eq (s : World) (dst n : Nat) (out : Async.Outcome) :
    store (cleanup dst n out) s = AsyncIteratorThenable.cleanup s dst n out := by
  rw [cleanup,store_test,store_read,AsyncIteratorThenable.cleanup]
  apply continue_eq; intro
  apply store_lookup; intro a
  cases a.route with
  | generated =>
    dsimp only
    rw [store_test,store_write,FromSyncComposition.settle_eq]
  | _ => rfl

def report (dst : Nat) (out : Async.Outcome) : Command :=
  match out with
  | .rejected e => .read fun s =>
    .write {s with extra := {s.extra with reports := s.extra.reports ++ [[e]]}}
      (settle dst unit)
  | _ => .blocked "expected rejection"

theorem report_eq (s : World) (dst : Nat) (out : Async.Outcome) :
    store (report dst out) s = notify s dst out := by
  cases out with
  | rejected => exact FromSyncComposition.settle_eq _ _ _
  | fulfilled => rfl

end JsProof.Test262.AsyncIteratorThenableComposition
