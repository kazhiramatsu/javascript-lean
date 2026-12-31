import ObjectIteratorDirect
import IteratorSpreadTrace

/-! An invalid return from @@iterator stops ArgumentListEvaluation
before next is retrieved. No target invocation or IteratorClose occurs.
A missing semantic rule is not a catchable ECMAScript error. -/
set_option backward.match.sparseCases false
namespace JsProof.Objects.SpreadAbort
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason)
variable {S : Type}

def NonObject : Value → Prop
  | .object _ => False
  | _ => True

def operations (a : Hooks S) (receiver symbol : Nat) :=
  Iteration.operations a true receiver symbol

def apply (a : Hooks S) (receiver symbol : Nat) (h : Heap S) (fuel : Nat)
    (target : Heap S → List Value → Outcome S Value) : Option (Outcome S Value) := do
  let r ← Spread.expand (operations a receiver symbol) h fuel
  match r.exit with
  | .exhausted => return target r.state r.items
  | .abrupt _ (some why) => return (why.completion,r.state)
  | .abrupt _ none => none

variable {a : Hooks S} {h u t : Heap S} {receiver symbol fn : Nat} {v : Value}

structure Returned (a : Hooks S) (receiver symbol : Nat) (h u t : Heap S) (fn : Nat) (v : Value) :
    Prop where
  found : Get a.call h receiver (.symbol symbol) (.object receiver) h.nodes.length
    (.normal (.object fn),u)
  callable : a.callable u fn = true
  invoked : a.call fn (.object receiver) [] u = (.normal v,t)
  invalid : NonObject v

theorem acquired (r : Returned a receiver symbol h u t fn v) :
    (operations a receiver symbol).method h = (.ok (.object fn),u) := by
  simp only [operations,Iteration.operations,Iteration.read,Iteration.reply,get_iff.mp r.found,
    r.callable,ite_true]

theorem rejected (r : Returned a receiver symbol h u t fn v) :
    (operations a receiver symbol).iterator u (.object fn) = (.error (some .typeError),t) := by
  have bad := r.invalid
  simp only [operations,Iteration.operations,Iteration.advance,Keyed.Constructor.call,
    r.callable,ite_true,r.invoked]
  cases v with
  | object => exact False.elim bad
  | _ => rfl

theorem stopped (r : Returned a receiver symbol h u t fn v) (fuel) :
    Spread.expand (operations a receiver symbol) h fuel =
      some ⟨.abrupt .iterator (some .typeError),t,[]⟩ :=
  Spread.iterator_failure (acquired r) (rejected r) fuel

theorem before_call (r : Returned a receiver symbol h u t fn v) :
    Spread.Expands (operations a receiver symbol) h ⟨.abrupt .iterator (some .typeError),t,[]⟩ ∧
    ∀ fuel target, apply a receiver symbol h fuel target = some (.typeError,t) := by
  refine ⟨Spread.expand_sound (stopped r 0),?_⟩
  intro fuel target
  rw [apply,stopped r]
  rfl

end JsProof.Objects.SpreadAbort
