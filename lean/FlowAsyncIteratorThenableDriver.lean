import FlowAsyncIteratorThenableObserve
import FlowAsyncFromObserve

/-! The assertion, cleanup and ordinary comparison paths use a common
processor. Their subscriptions differ, including whether the completion
observer is passed a value. -/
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

def dispatch (src dst : Nat) (event : Event) (out : Async.Outcome) : Command :=
  match event with
  | .assimilate body =>
    require (out = unit) (fire dst src (.object actor) (pair dst) body)
  | .unwrap => unwrap dst out
  | .next => next src dst out
  | .element => value dst false out
  | .mapped => value dst true out
  | .finish => done src dst out
  | .compare check => compare dst check out
  | .cleanup n => cleanup dst n out
  | .notify => report dst out

theorem dispatch_eq (s : World) (src dst : Nat) (event : Event) (out : Async.Outcome) :
    store (dispatch src dst event out) s = step s src dst event out := by
  cases event with
  | assimilate => dsimp only [dispatch,AsyncIteratorThenable.step]; rw [store_require,fire_eq]
  | unwrap => exact unwrap_eq _ _ _
  | next => exact next_eq _ _ _ _
  | element | mapped => exact value_eq _ _ _ _
  | finish => exact done_eq _ _ _ _
  | compare => exact compare_eq _ _ _ _
  | cleanup => exact cleanup_eq _ _ _ _
  | notify => exact report_eq _ _ _

def ops : FromAssertionComposition.Ops model :=
  ⟨launch,dispatch,.done (),launch_eq,dispatch_eq,fun _ => rfl⟩

def subscribe (main subject : Nat) (check : Check) : Command :=
  match check with
  | .cleanup n => FromSyncComposition.notify subject main (.step (.cleanup n)) (.step .notify)
  | _ => FromSyncComposition.notify subject main (.step (.compare check)) .report

theorem subscribe_eq (s : World) (main subject : Nat) (check : Check) :
    store (subscribe main subject check) s =
      (match check with
      | .cleanup n => do
        let u ← AsyncIteratorReject.Assertion.waitOn s subject main (.step (.cleanup n))
        AsyncIteratorReject.Assertion.attach u main (.step .notify)
      | _ => do
        let u ← AsyncIteratorReject.Assertion.waitOn s subject main (.step (.compare check))
        AsyncIteratorReject.Assertion.attach u main .report) := by
  cases check <;> dsimp only [subscribe] <;>
    exact FromSyncComposition.notify_via _ _ _ _ _
      FromAssertionComposition.wait_eq FromAssertionComposition.attach_eq

def initial := FromAssertionComposition.initial model

def begin (req : Request) (check : Check) : Command :=
  allocate.bind fun main => allocate.bind fun subject =>
    (launch subject req).bind fun _ => subscribe main subject check

def start (p : AsyncIteratorThenable.Program) : Command :=
  match p.check with
  | .rejects ctor place => FromAssertionComposition.start ops [⟨p.request,ctor,place⟩]
  | _ => begin p.request p.check

theorem begin_eq (req : Request) (check : Check) :
    store (begin req check) initial =
      (do
        let (main,s) := AsyncIteratorReject.Assertion.allocate initial
        let (subject,s) := AsyncIteratorReject.Assertion.allocate s
        let t ← AsyncIteratorThenable.launch s subject req
        match check with
        | .cleanup n =>
          let u ← AsyncIteratorReject.Assertion.waitOn t subject main (.step (.cleanup n))
          AsyncIteratorReject.Assertion.attach u main (.step .notify)
        | _ =>
          let u ← AsyncIteratorReject.Assertion.waitOn t subject main (.step (.compare check))
          AsyncIteratorReject.Assertion.attach u main .report) := by
  rw [begin,store_bind,FromSyncComposition.allocate_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  rw [store_bind,FromSyncComposition.allocate_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  dsimp only [AsyncIteratorReject.Assertion.allocate]
  apply store_after (launch_eq _ _ _); intro
  exact subscribe_eq _ _ _ _

theorem start_eq (p : AsyncIteratorThenable.Program) : store (start p) initial = p.start := by
  unfold start Program.start
  cases p.check with
  | rejects ctor place =>
    dsimp only
    exact FromAssertionComposition.start_eq _ _
  | _ => dsimp only; rw [begin_eq]; rfl

end JsProof.Test262.AsyncIteratorThenableComposition
