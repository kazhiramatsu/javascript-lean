import FlowAsyncPromiseInvokeSetup

/-!
Read the actual rejected payload at the head of the FIFO. Compare every
source assertion up to the first failure, then settle the derived promise.
An inline report is emitted only for the successful observer.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseInvokeComposition
open AsyncPromiseInvoke
open AsyncPromiseIter (Event Ledger Batch)
open Flow.Linear (Code effect machine expansion store fetch insist isolate)
open Flow.Linear.Record (notes record notes_eq record_eq)

open AsyncPromiseIter (Verdict)
open AsyncLedger (batch settleAt)

def receive {A : Type} (select : Async.Job AsyncPromiseIter.Work → Option A) : Code Batch A :=
  .read fun b =>
    match b.ledger.queue with
    | [] => .blocked "no pending reaction"
    | j::rest => fetch (select j) fun a => .write (b.shift rest) (.done a)

theorem receive_eq {A : Type} (select : Async.Job AsyncPromiseIter.Work → Option A)
    (b : Batch) :
    effect (receive select) b = match b.ledger.queue with
      | [] => none
      | j::rest => (select j).map (fun a => (a,b.shift rest)) := by
  rw [receive,effect]
  cases b.ledger.queue with
  | nil => rfl
  | cons j tail => dsimp only; cases select j <;> rfl

def takeError : Async.Job AsyncPromiseIter.Work → Option Async.Value
  | (.inspect,.rejected v) => some v
  | _ => none

theorem tests_eq (es : Log) (v : Async.Value) (tests : List Assertion) :
    tests.all (Assertion.holds es v) = accepts es v tests := by
  induction tests with
  | nil => rfl
  | cons x xs ih => rw [List.all_cons,accepts,ih]

def post (route : Route) (v : Async.Value) (ok : Bool) : Code Batch Unit :=
  let answer : Verdict := if ok then .verified else .assertion
  let issued := if route == .inlineReport && ok then [true] else []
  (settleAt batch 1 answer.result).bind fun _ => .read fun b =>
    .write {b with
      verdict := some answer,inspected := some (.rejected v),
      notices := b.notices ++ issued} (.done ())

theorem post_eq (route : Route) (v : Async.Value) (ok : Bool) (b : Batch) :
    store (post route v ok) b = publish route b v ok := by
  rw [post,publish]
  dsimp only
  rw [Flow.Linear.store_then,AsyncLedger.settleAt_eq]
  let answer : Verdict := if ok then .verified else .assertion
  change ((b.ledger.settle 1 answer.result).map _ >>= _) = _
  cases b.ledger.settle 1 answer.result <;> rfl

def react (f : File) (log : Log) : Code Batch Unit :=
  (receive takeError).bind fun v =>
    (AsyncLedger.test (Assertion.holds log v) (f.first :: f.checks)).bind (post f.route v)

theorem react_eq (f : File) (log : Log) (b : Batch) :
    store (react f log) b = inspect f log b := by
  rw [react,Flow.Linear.store_bind,receive_eq,inspect]
  cases b.ledger.queue with
  | nil => rfl
  | cons j tail =>
    obtain ⟨task,r⟩ := j
    cases task with
    | inspect =>
      cases r with
      | fulfilled => rfl
      | rejected v =>
        dsimp only [takeError,Option.map,Option.bind_eq_bind,Option.bind]
        rw [Flow.Linear.store_bind,AsyncLedger.test_eq,tests_eq]
        exact post_eq f.route v _ (b.shift tail)
    | _ => rfl

end JsProof.Test262.AsyncPromiseInvokeComposition
