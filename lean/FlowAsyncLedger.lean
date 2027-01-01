import FlowAsyncTaskStore
import Test262AsyncPromiseIterLedger

/-!
Primitive combinator operations on the shared native ledger. Reserve
the child for a host job only when the observer delegates the report.
Native registration and settlement are individual queue operations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncLedger
open AsyncPromiseIter (Ledger Batch Work)
open Async (Outcome)
open Flow.Linear (Code effect store machine expansion fetch insist)

abbrev Step := Code Ledger

def alloc : Step Unit := AsyncTaskComposition.apply .alloc

def settle (i : Nat) (r : Outcome) : Step Unit :=
  AsyncTaskComposition.apply (.settle i r)

def on (i : Nat) (j : Work) : Step Unit := AsyncTaskComposition.apply (.on i j)

theorem alloc_eq (s : Ledger) : store alloc s = some s.alloc := rfl

theorem settle_eq (i : Nat) (r : Outcome) (s : Ledger) :
    store (settle i r) s = s.settle i r := by
  rw [settle,store,AsyncTaskComposition.apply_eq,AsyncEdge.Op.apply]
  cases s.settle i r <;> rfl

theorem on_eq (i : Nat) (j : Work) (s : Ledger) :
    store (on i j) s = s.subscribe i j := by
  rw [on,store,AsyncTaskComposition.apply_eq,AsyncEdge.Op.apply]
  cases s.subscribe i j <;> rfl

def allocate (chain : Bool) : Step Unit :=
  alloc.bind fun _ => alloc.bind fun _ => if chain then alloc else .done ()

theorem allocate_eq (chain : Bool) (s : Ledger) :
    store (allocate chain) s = some (if chain then s.alloc.alloc.alloc else s.alloc.alloc) := by
  cases chain <;> rfl

def connect (chain : Bool) : Step Unit :=
  if chain then (on 0 .inspect).bind fun _ => on 1 .report else on 0 .inspect

theorem connect_eq (chain : Bool) (s : Ledger) :
    store (connect chain) s =
      if chain then AsyncPromiseIter.listen s else s.subscribe 0 .inspect := by
  cases chain with
  | false => exact on_eq ..
  | true =>
    rw [connect,ite_eq_left rfl,Flow.Linear.store_then,on_eq,AsyncPromiseIter.listen]
    cases s.subscribe 0 .inspect with
    | none => rfl
    | some t => exact on_eq 1 .report t

def slot (r : Outcome) : Step Nat :=
  .read fun s => alloc.bind fun _ =>
    (settle s.fresh r).bind fun _ => .done s.fresh

theorem slot_eq (r : Outcome) (s : Ledger) :
    effect (slot r) s = (s.alloc.settle s.fresh r).map (Prod.mk s.fresh) := by
  rw [slot,effect,Flow.Linear.resume,alloc_eq]
  change effect _ s.alloc = _
  rw [Flow.Linear.resume,settle_eq]
  cases s.alloc.settle s.fresh r <;> rfl

end JsProof.Test262.AsyncLedger
