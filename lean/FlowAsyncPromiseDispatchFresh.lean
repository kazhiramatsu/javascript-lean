import FlowAsyncLedger
import FlowLinearCollect
import Test262AsyncPromiseDispatchVisit

/-!
A numeral is initially unboxed and is wrapped at resolve. Settled
sources allocate during argument evaluation. A promise passed to its
own constructor is reused without a fresh slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseDispatchComposition
open AsyncPromiseDispatch
open AsyncPromiseIter (Ledger Work Batch)
open AsyncLedger (Step)
open Async (Outcome)
open Flow.Linear (Code effect store machine expansion fetch insist)

theorem slot_eq (r : Outcome) (s : Ledger) :
    effect (AsyncLedger.slot r) s = (fresh s r).map Prod.swap := by
  rw [AsyncLedger.slot_eq,fresh]
  cases s.alloc.settle s.fresh r <;> rfl

def promise (r : Outcome) : Step Argument :=
  (AsyncLedger.slot r).bind fun id => .done (.promise id)

theorem promise_eq (r : Outcome) (s : Ledger) :
    effect (promise r) s = (fresh s r).map (fun p => (.promise p.2,p.1)) := by
  rw [promise,Flow.Linear.sequence,slot_eq]
  cases fresh s r with
  | none => rfl
  | some p => cases p; rfl

def createSlot : SourceValue → Step Argument
  | .numeral n => .done (.numeral n)
  | .resolved => promise AsyncPromiseIter.undef
  | .rejected n => promise (.rejected (numberValue n))

theorem source_eq (x : SourceValue) (s : Ledger) :
    effect (createSlot x) s = (create s x).map Prod.swap := by
  cases x with
  | numeral => rfl
  | resolved =>
    rw [createSlot,promise_eq,create]
    cases fresh s AsyncPromiseIter.undef with
    | none => rfl
    | some p => cases p; rfl
  | rejected n =>
    rw [createSlot,promise_eq,create]
    cases fresh s (.rejected (numberValue n)) with
    | none => rfl
    | some p => cases p; rfl

theorem sources : Flow.Linear.Collects createSlot create materialize :=
  ⟨source_eq,fun _ => rfl,fun _ _ _ => rfl⟩

def resolveOne (frame : Bound) : Step Nat :=
  match frame.target,frame.receiver,frame.args with
  | .resolve,_,[.numeral n] => AsyncLedger.slot (.fulfilled (numberValue n))
  | .resolve,.native,[.promise id] => .done id
  | _,_,_ => .blocked "unsupported resolve receiver or arguments"

theorem resolve_eq (frame : Bound) (s : Ledger) :
    effect (resolveOne frame) s = (resolve s frame).map Prod.swap := by
  obtain ⟨target,receiver,xs⟩ := frame
  cases target with
  | andThen => rfl
  | resolve =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      cases xs with
      | cons => cases x <;> cases receiver <;> rfl
      | nil =>
        cases x with
        | numeral n => exact slot_eq (.fulfilled (numberValue n)) s
        | promise => cases receiver <;> rfl

def attach (ctx : Context) (index id : Nat) : Step Unit :=
  .read fun s =>
    let target := delegateThen ctx id
    AsyncLedger.alloc.bind fun _ =>
      AsyncLedger.on target.receiver (.element index ctx.input.length s.fresh)

theorem attach_eq (ctx : Context) (index id : Nat) (s : Ledger) :
    store (attach ctx index id) s = subscribe ctx s index id := by
  rw [attach,Flow.Linear.store_read,Flow.Linear.store_then,AsyncLedger.alloc_eq]
  exact AsyncLedger.on_eq _ _ s.alloc

end JsProof.Test262.AsyncPromiseDispatchComposition
