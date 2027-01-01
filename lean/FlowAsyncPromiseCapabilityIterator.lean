import FlowAsyncPromiseCapabilityConstruct
import Test262AsyncPromiseCapabilityIterator

/-!
Compile the iterator prefix and abrupt exits of Promise combinators.
The position decides whether cleanup runs before rejection. Exhaustion
keeps the rejection even if the iterator had a return method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncPromiseCapabilityComposition
open AsyncPromiseCapability hiding Flow
open PromiseMethod (Pair World Job)
open Flow.Linear (Code effect store fetch insist expansion)
open Flow.Linear.Builder (Fragment)
open Async (Outcome)


def step (it : Iterable) : Compiled (advance it) := by
  cases it with
  | empty => refine bind (note (.arrayNext .done)) fun _ => ?_; exact ret _
  | custom =>
    refine bind (note .acquire) fun _ => ?_
    refine bind (note (.next .done)) fun _ => ?_
    exact ret _
  | singleton => refine bind (note (.arrayNext .live)) fun _ => ?_; exact ret _

def cleanup (it : Cursor) : Compiled (close it) := by
  unfold close
  cases it.position with
  | done => exact ret ()
  | live => exact note (.close it.returnMethod)

def errors : Compiled aggregate := by
  unfold aggregate
  refine bind (make false) fun e => ?_
  refine bind (make false) fun xs => ?_
  exact bind (note (.aggregate e xs)) fun _ => ret e

def array : Compiled resultArray := by
  unfold resultArray
  refine bind (make false) fun vs => ?_
  exact bind (note (.array vs)) fun _ => ret vs

def execute (op : Combinator) (b : Builder) (outer : Capability)
    (poison : Bool) (it : Cursor) : Compiled (perform op b outer poison it) := by
  unfold perform
  cases it.position with
  | done =>
    cases it.value with
    | some => exact halt
    | none =>
      cases op with
      | all | allSettled => exact bind array (call outer.resolve)
      | any => refine bind errors fun e => ?_; exact ret _
  | live =>
    cases it.value with
    | none => exact halt
    | some v =>
      cases poison with
      | true => refine bind (make true) fun e => ?_; exact ret _
      | false =>
        refine bind (castValue b v) fun r => ?_
        cases r with
        | abrupt => exact ret _
        | normal => exact halt

def reject (outer : Capability) (e : Async.Value) : Compiled (rejectOutcome outer e) := by
  unfold rejectOutcome
  refine bind (call outer.reject e) fun r => ?_
  cases r with
  | normal => exact ret ()
  | abrupt => exact halt

def onExit (outer : Capability) (it : Cursor) (r : AsyncPromiseCapability.Completion Unit) :
    Compiled (ifAbrupt outer it r) := by
  cases r with
  | normal => exact ret ()
  | abrupt e => exact bind (cleanup it) fun _ => reject outer e

def combine (op : Combinator) (b : Builder) (poison : Bool) (it : Iterable) :
    Compiled (collect op b poison it) := by
  unfold collect
  refine bind inspect fun s => ?_
  refine bind (build b) fun outer => ?_
  refine bind (note (.resolveRead poison)) fun _ => ?_
  refine bind (step it) fun cur => ?_
  refine bind (execute op b outer poison cur) fun r => ?_
  exact bind (onExit outer cur r) fun _ => ret s.world.fresh

theorem end_no_close (s : State) (has : Bool) (outer : Capability) (e : Async.Value) :
    effect (onExit outer ⟨.done,has,none⟩ (.abrupt e)).code s =
      effect (reject outer e).code s := by
  rw [Fragment.runs,Fragment.runs]
  exact abrupt_after_done s outer has e

theorem live_close (s : State) (has : Bool) (outer : Capability) (v e : Async.Value) :
    effect (onExit outer ⟨.live,has,some v⟩ (.abrupt e)).code s =
      effect (reject outer e).code {s with actions := s.actions ++ [.close has]} := rfl

end JsProof.Test262.AsyncPromiseCapabilityComposition
