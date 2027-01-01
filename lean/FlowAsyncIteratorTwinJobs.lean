import FlowAsyncIteratorTwinActions
import Test262AsyncIteratorTwinJobs

/-! One FIFO drives both lanes. A completed adapter request is routed to
the slot with the matching destination. Its close listener rejects with
the saved mapper exception for every inner outcome. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
namespace JsProof.Test262.AsyncIteratorTwinComposition
open AsyncIteratorTwin hiding store
open AsyncIteratorClose (leaveRequest leaving)
open AsyncIteratorCopy (Cell)
open Flow.Linear (effect store sequence store_bind store_fetch store_then
  store_read store_write store_test fetch require store_require insist
  store_on store_lookup store_after continue_eq)
open FromSyncComposition (allocate on attach settle)
open Values (Datum)
open Objects Iteration
open IteratorCells (Memory)
open IteratorCells.Id (source)
open Assign (indexKey)
open GeneratorMeta (V)
open AsyncIteratorCopy (request)
open Keyed.Constructor (doneKey valueKey)
open Assignment.Closing (returnKey)
open GeneratorMeta (key)

def act (src dst : Nat) (event : Event) (out : Async.Outcome) : Action :=
  .read fun s => match event with
    | .answer side k => fetch (slot s side) fun a =>
      insist (decide (a.dst = dst ∧ a.waiting = none)) <| fetch (s.answer src out) fun
      | .item _ true => finishLane side a k
      | .item x false =>
        match x.value with
        | .scalar d => match side with
          | .first => copy a k (.primitive d)
          | .second => fail a k (.primitive d)
        | _ => .blocked "non-scalar input"
      | _ => .blocked "adapter reply"
    | .closed reason =>
      .write (update s {pool s with resumed := true}) (settle dst (.rejected reason))

theorem act_eq (s : World) (src dst : Nat) (event : Event) (out : Async.Outcome) :
    store (act src dst event out) s = AsyncIteratorTwin.act s src dst event out := by
  rw [act,store_read,AsyncIteratorTwin.act.eq_def]
  cases event with
  | closed => exact FromSyncComposition.settle_eq _ _ _
  | answer side k =>
    apply store_lookup; intro a
    rw [store_test]
    apply continue_eq; intro
    apply store_lookup; intro reply
    cases reply with
    | reject => rfl
    | item x done =>
      cases done with
      | true => exact finishLane_eq _ _ _ _
      | false =>
        dsimp only
        rw [ite_eq_right Bool.false_ne_true]
        cases x.value with
        | scalar d =>
          cases side with
          | first => exact copy_eq _ _ _ _
          | second => exact fail_eq _ _ _ _
        | _ => rfl

def ops : FromAssertionComposition.Ops model :=
  ⟨enter .second,act,.done (),enter_eq .second,act_eq,fun _ => rfl⟩

def handle : Job → Action
  | (.resume id src wait tail,out) => wake id src wait tail out
  | (.client src dst k,out) => FromAssertionComposition.client ops src dst k out

theorem handle_eq (j : Job) (s : World) :
    store (handle j) s = dispatch s j := by
  rcases j with ⟨k,out⟩
  cases k with
  | resume => exact wake_eq _ _ _ _ _ _
  | client => exact FromAssertionComposition.handles ops _ _ _ _ _

def processor : LinearJobs.Processor World Job where
  fifo := engine
  handle := handle
  job := by
    intro j s t
    rw [← Flow.Linear.runs_iff,Flow.Linear.store_iff,handle_eq]
    rfl

def start (p : AsyncIteratorTwin.Program) : Action :=
  allocate.bind fun main => allocate.bind fun left =>
    (enter .first left p.first).bind fun _ =>
      (FromAssertionComposition.drive ops main p.assertion).bind fun _ =>
        attach main .report

theorem start_eq (p : AsyncIteratorTwin.Program) :
    store (start p) empty = p.start := by
  rw [start,store_bind,FromSyncComposition.allocate_eq,Program.start]
  dsimp only [Option.bind_eq_bind,Option.bind,AsyncIteratorReject.Assertion.allocate]
  rw [store_bind,FromSyncComposition.allocate_eq]
  dsimp only [Option.bind_eq_bind,Option.bind]
  apply store_after (enter_eq _ _ _ _); intro
  apply store_after (FromAssertionComposition.drive_eq ops _ _ _); intro
  exact FromAssertionComposition.attach_eq _ _ _

end JsProof.Test262.AsyncIteratorTwinComposition
