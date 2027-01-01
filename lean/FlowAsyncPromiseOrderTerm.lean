import FlowAsyncPromiseOrderCollect
import FlowClassEvents
import Test262AsyncPromiseOrderLaunch

/-!
Expressions supplied to a combinator run left to right. Nested
combinators register their listeners before the parent reservation.
The same proof works at either expression depth.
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


def leaf : Leaf → Code Async.Value
  | .literal v => .done (.scalar v)
  | .head h => (lift (PromiseMethodComposition.start h)).bind fun i => .done (.promise i)

variable {A : Type}

def Compiles (code : A → Code Async.Value) (eval : Eval A) : Prop :=
  ∀ x s, effect (code x) s = eval s x

theorem leaf_eq : Compiles leaf AsyncPromiseOrder.leaf := by
  intro x s
  cases x with
  | literal => rfl
  | head h =>
    rw [leaf,Flow.Linear.sequence,lift_eq,PromiseNative.head_eq,AsyncPromiseOrder.leaf]
    cases PromiseMethod.start s.world h with
    | none => rfl
    | some p => cases p; rfl

theorem arguments_eq {code : A → Code Async.Value} {eval : Eval A} (law : Compiles code eval)
    (xs : List A) (s : State) :
    effect (Flow.Events.compile code xs) s = arguments eval s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [Flow.Events.compile,Flow.Linear.sequence,law,arguments]
    cases eval s x with
    | none => rfl
    | some p =>
      obtain ⟨v,t⟩ := p
      dsimp only [Option.bind_eq_bind,Option.bind]
      rw [Flow.Linear.sequence,ih]
      cases arguments eval t xs with
      | none => rfl
      | some q => cases q; rfl

theorem arguments_iff {code : A → Code Async.Value} {eval : Eval A} (law : Compiles code eval)
    {xs : List A} {s t : State} {vs : List Async.Value} :
    Flow.VM.Trace expansion (Flow.VM.start (Flow.Events.compile code xs) s)
      (Flow.VM.start (.done vs) t) ↔ ValuesOf eval s xs vs t := by
  rw [Flow.Linear.trace_iff,arguments_eq law,AsyncPromiseOrder.arguments_iff]

def begin (code : A → Code Async.Value) : Origin A → Code Async.Value
  | .simple v => leaf v
  | .collect op xs => (Flow.Events.compile code xs).bind (collect op)

theorem begins {code : A → Code Async.Value} {eval : Eval A}
    (law : Compiles code eval) : Compiles (begin code) (AsyncPromiseOrder.begin eval) := by
  intro term s
  cases term with
  | simple v => exact leaf_eq v s
  | collect op xs =>
    rw [begin,Flow.Linear.sequence,arguments_eq law,AsyncPromiseOrder.begin]
    cases arguments eval s xs with
    | none => rfl
    | some p => obtain ⟨vs,t⟩ := p; exact collect_eq op vs t

def evaluate (code : A → Code Async.Value) (x : Term A) : Code Async.Value :=
  (begin code x.start).bind fun v => chain v x.links

theorem evaluate_eq {code : A → Code Async.Value} {eval : Eval A}
    (law : Compiles code eval) : Compiles (evaluate code) (AsyncPromiseOrder.evaluate eval) := by
  intro x s
  rw [evaluate,Flow.Linear.sequence,begins law,AsyncPromiseOrder.evaluate]
  cases AsyncPromiseOrder.begin eval s x.start with
  | none => rfl
  | some p => obtain ⟨v,t⟩ := p; exact chain_eq v x.links t

theorem expression :
    Compiles (evaluate (evaluate leaf))
      (AsyncPromiseOrder.evaluate (AsyncPromiseOrder.evaluate AsyncPromiseOrder.leaf)) :=
  evaluate_eq (evaluate_eq leaf_eq)

end JsProof.Test262.AsyncPromiseOrderComposition
