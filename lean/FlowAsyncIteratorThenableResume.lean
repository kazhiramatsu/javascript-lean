import FlowAsyncIteratorThenableWrite

/-! A mapper result is observed through another promise. A synchronous
throw settles the outer promise immediately. The two paths cannot share
a fulfilled continuation before the mapper job is delivered. -/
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

def mapped (dst : Nat) (out : Async.Outcome) : Command :=
  (FromSyncComposition.result out).bind fun id => on id dst (.step .mapped)

theorem mapped_eq (s : World) (dst : Nat) (out : Async.Outcome) :
    store (mapped dst out) s = AsyncIteratorThenable.mapped s dst out := by
  rw [mapped,AsyncIteratorThenable.mapped]
  apply store_on (FromSyncComposition.result_eq _ _)
  intro id t; exact FromAssertionComposition.wait_eq _ _ _ _

def consume (dst : Nat) (x : Async.Value) : Command :=
  .read fun s => fetch s.extra.state.current fun a =>
    match a.request.mapper with
    | .absent => write dst a x
    | .identity _ =>
      insist (decide (x = expected)) (resolveObject a (mapped dst (.fulfilled x)))
    | .raise isAsync =>
      match a.route with
      | .element _ => if isAsync then mapped dst thrown else settle dst thrown
      | _ => .blocked "unexpected mapper throw"

theorem consume_eq (s : World) (dst : Nat) (x : Async.Value) :
    store (consume dst x) s = AsyncIteratorThenable.consume s dst x := by
  rw [consume,store_read,AsyncIteratorThenable.consume]
  apply store_lookup; intro a
  cases a.request.mapper with
  | absent => exact write_eq _ _ _ _
  | identity =>
    dsimp only
    rw [store_test]
    apply continue_eq; intro
    rw [resolveObject_eq,mapped_eq]
    apply continue_eq; intro v
    cases v with
    | primitive d => cases d <;> rfl
    | _ => rfl
  | raise b =>
    dsimp only
    cases a.route with
    | element =>
      cases b with
      | true => exact mapped_eq _ _ _
      | false => exact FromSyncComposition.settle_eq _ _ _
    | _ => rfl

def value (dst : Nat) (done : Bool) (out : Async.Outcome) : Command :=
  match out with
  | .rejected _ => settle dst out
  | .fulfilled x =>
    if done then .read fun s => fetch s.extra.state.current fun a => write dst a x
    else consume dst x

theorem value_eq (s : World) (dst : Nat) (done : Bool) (out : Async.Outcome) :
    store (value dst done out) s = resumeValue s dst done out := by
  cases out with
  | rejected => exact FromSyncComposition.settle_eq _ _ _
  | fulfilled =>
    cases done with
    | false => exact consume_eq _ _ _
    | true =>
      dsimp only [value,resumeValue]
      rw [ite_eq_left rfl,ite_eq_left rfl,store_read]
      apply store_lookup; intro a
      exact write_eq _ _ _ _

def next (src dst : Nat) (out : Async.Outcome) : Command :=
  .read fun s => fetch (s.answer src out) fun
    | .item v false => consume dst v.value
    | .reject _ => settle dst out
    | _ => .blocked "expected one item"

theorem next_eq (s : World) (src dst : Nat) (out : Async.Outcome) :
    store (next src dst out) s = resumeNext s src dst out := by
  rw [next,store_read,resumeNext]
  apply store_lookup; intro ans
  cases ans with
  | item v b =>
    cases b with
    | false => exact consume_eq _ _ _
    | true => rfl
  | reject => exact FromSyncComposition.settle_eq _ _ _

def done (src dst : Nat) (out : Async.Outcome) : Command :=
  .read fun s => fetch (s.answer src out) fun
    | .item _ true => fetch s.extra.state.current (finish dst)
    | _ => .blocked "expected done"

theorem done_eq (s : World) (src dst : Nat) (out : Async.Outcome) :
    store (done src dst out) s = resumeDone s src dst out := by
  rw [done,store_read,resumeDone]
  apply store_lookup; intro ans
  cases ans with
  | item v b =>
    cases b with
    | false => rfl
    | true =>
      dsimp only
      apply store_lookup; intro
      exact finish_eq _ _ _
  | _ => rfl

end JsProof.Test262.AsyncIteratorThenableComposition
