import FlowAsyncPromiseOrderStart

/-!
A missing handler forwards its argument. A user callback starts with
one actual argument. Return, throw and failed assertions bypass the rest
of that callback while preserving the sequence built so far.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseOrderComposition
open AsyncPromiseOrder
open PromiseMethod (World Pair Job)
open PromiseMethodComposition (Small)
open Async (Outcome)
open Flow.Linear (effect machine expansion fetch insist)


def report (arg : Async.Value) : Small Outcome :=
  .read fun w => .write (w.report arg) (.done Async.unitResult)

def block (s : State) (arg : Async.Value) : List Command → Small Outcome
  | [] => .done Async.unitResult
  | .fail::_ =>
    .read fun w => .write {w with nextObject := w.nextObject+1}
      (.done (.rejected (.testError w.nextObject)))
  | .returnSequence::_ =>
    .read fun w => fetch (test s arg w .sequence) fun ok =>
      let r := checked w ok
      .write r.2 (.done r.1)
  | .push n::xs => (push n).bind fun _ => block s arg xs
  | .assert q::xs =>
    .read fun w => fetch (test s arg w q) fun ok =>
      if ok then .write (w.check true) (block s arg xs)
      else .write (PromiseMethod.failed w).2 (.done (PromiseMethod.failed w).1)

theorem block_eq (s : State) (arg : Async.Value) (xs : List Command) (w : World) :
    effect (block s arg xs) w = AsyncPromiseOrder.block s arg w xs := by
  induction xs generalizing w with
  | nil => rfl
  | cons op xs ih =>
    cases op with
    | fail => rfl
    | returnSequence =>
      rw [block,effect,AsyncPromiseOrder.block]
      cases test s arg w .sequence <;> rfl
    | push n =>
      rw [block,Flow.Linear.resume,push_eq,AsyncPromiseOrder.block]
      cases w.append {} (.literal (.number (Values.Number.ofNat n))) with
      | none => rfl
      | some t => exact ih t
    | assert q =>
      rw [block,effect,AsyncPromiseOrder.block]
      cases test s arg w q with
      | none => rfl
      | some b =>
        cases b with
        | false => rfl
        | true => exact ih (w.check true)

def callback (s : State) (r : Outcome) : Handler → Small Outcome
  | .absent => .done r
  | .done => .read fun w => .write (w.log (.argumentCount 1)) (report (PromiseMethod.value r))
  | .code xs => .read fun w =>
    .write (w.log (.argumentCount 1)) (block s (PromiseMethod.value r) xs)

theorem callback_eq (s : State) (r : Outcome) (h : Handler) :
    effect (callback s r h) s.world = AsyncPromiseOrder.callback s r h := by
  cases h with
  | absent | done => rfl
  | code xs => exact block_eq s (PromiseMethod.value r) xs (s.world.log (.argumentCount 1))

def client (s : State) (child : Pair) (r : Outcome) (link : Link) : Small Unit :=
  (callback s r (link.choose r)).bind (PromiseNative.attempt child)

theorem client_eq (s : State) (child : Pair) (r : Outcome) (link : Link) :
    Flow.Linear.store (client s child r link) s.world = AsyncPromiseOrder.client s child r link := by
  rw [client,Flow.Linear.store_bind,callback_eq,AsyncPromiseOrder.client]
  cases AsyncPromiseOrder.callback s r (link.choose r) with
  | none => rfl
  | some p => obtain ⟨answer,w⟩ := p; exact PromiseNative.attempt_eq child answer w

end JsProof.Test262.AsyncPromiseOrderComposition
