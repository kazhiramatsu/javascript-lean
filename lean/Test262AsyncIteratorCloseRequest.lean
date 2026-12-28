import Test262AsyncIteratorCloseRealm

/-!
The first synchronous method returns an iterator result immediately
and its adapter awaits the wrapped value. A native async method instead
provides a fulfilled promise of an object. The reaction must retrieve
the same object and read done before value.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorClose
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Iteration
open KeyedTable.Read (take text word datum Reader)
open Keyed.Constructor (nextKey valueKey doneKey)
open Assign (lengthKey indexKey)
open IteratorObjects (iteratorKey)
open IteratorCells (State Memory)
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)
open Assignment.Closing (returnKey)
open AsyncIteratorReject (Tokens Parts)
open AsyncIteratorReject.Assertion (Constructor Placement Case allocate waitOn)
open AsyncIteratorCopy (Cell Item)

inductive Event where
  | asyncNext (result : Nat)
  | syncNext
  | mapFailed (ctor : Constructor)
  | closed (original : Constructor)
  | tick (count : Nat)
  | mark

structure Trace where
  current : Option Active := none
  started : Bool := false
  closes : Nat := 0
  pending : Option Nat := none
  resumed : Bool := false
  observed : Bool := false
  notified : Bool := false

abbrev World := AsyncIteratorReject.Assertion.World Attempt Event Trace

def replace (s : World) (t : Trace) : World :=
  {s with extra:={s.extra with state:=t}}

def startCall (s : World) (a : Active) : World :=
  replace s {s.extra.state with current:=some a,started:=true}

def ready (s : World) (out : Async.Outcome) (dst : Nat) (k : Event) : Option World := do
  let (id,t) := allocate s
  waitOn (← t.settle id out) id dst (.step k)

theorem ready_queue (s : World) (dst : Nat) (k : Event) (out : Async.Outcome)
    (allowed : out.supported = true) :
    let src := s.tasks.fresh
    ∃ t, ready s out dst k = some t ∧ t.extra = s.extra ∧
      t.tasks.queue = s.tasks.queue ++ [(.client src dst (.step k),out)] ∧
      t.tasks.lookup src = some (.settled out) := by
  let tasks := s.tasks.alloc.notify s.tasks.fresh [] out
  have settled : tasks.lookup s.tasks.fresh = some (.settled out) :=
    s.tasks.alloc.put_here _ _
  let message : AsyncFromSync.Message (AsyncIteratorReject.Assertion.Handler Attempt Event) :=
    .client s.tasks.fresh dst (.step k)
  let after := {tasks with
    queue:=tasks.queue ++ [(message,out)]
    unhandled:=tasks.unhandled.erase s.tasks.fresh}
  refine ⟨{s with tasks:=after},?_,rfl,?_,settled⟩
  · exact repack (repack (Async.State.settle_pending s.tasks.allocated _ allowed) rfl)
      (repack (Async.State.subscribe_settled settled _) rfl)
  · change (s.tasks.queue ++ []) ++ _ = _
    rw [List.append_nil]

def result (id : Nat) := Async.Outcome.fulfilled (.object (1024+id))

def synchronous (s : World) (subject : Nat) (x : Item) : Option World := do
  let (id,t) ← s.submit AsyncIteratorCopy.request (AsyncIteratorCopy.plan x false)
  waitOn t id subject (.step .syncNext)

def submit (s : World) (subject : Nat) (a : Active) : Option World := do
  match a.attempt.source with
  | .literal .. =>
    let (false,x,t) ← AsyncIteratorCopy.nextSync a.heap a.iterator a.fn a.promises | none
    synchronous (startCall s {a with heap:=t}) subject x
  | .custom ch =>
    guard (a.fn = nextMethod ∧ a.iterator = source)
    let (id,t) := IteratorResult.create a.heap root (ArrayFrom.index ch.value) false
    let u := startCall s {a with heap:=t}
    if ch.asyncSource then ready u (result id) subject (.asyncNext id)
    else
      let some (.primitive (.flag false)) := Indexed.read t id doneKey | none
      let v ← Indexed.read t id valueKey
      let item ← AsyncIteratorCopy.convert [] v
      synchronous u subject item

/-- Reserve distinct addresses for the subject's possible errors.
    AsyncFromSync uses id + 5 for each iterator result. A rejection
    object must never alias the preceding result. -/
def disjoint (s : World) (subject : Nat) : World :=
  {s with tasks:={s.tasks with fresh:=max s.tasks.fresh (3*subject+3)}}

theorem reserved (s : World) (i : Nat) :
    s.tasks.fresh ≤ (disjoint s i).tasks.fresh ∧
    3*i+2 < (disjoint s i).tasks.fresh ∧
    (disjoint s i).tasks.queue = s.tasks.queue ∧
    (disjoint s i).tasks.table = s.tasks.table :=
  ⟨Nat.le_max_left ..,Nat.le_max_right ..,rfl,rfl⟩

def launch (s : World) (subject : Nat) (a : Attempt) : Option World := do
  guard (!s.extra.state.started)
  submit (disjoint s subject) subject (← setup a)

def receive (h : Memory) (id : Nat) (r : Async.Outcome) : Option V := do
  guard (decide (r = result id))
  let .primitive (.flag false) ← Indexed.read h id doneKey | none
  Indexed.read h id valueKey

theorem object_read {h id r v} (ok : receive h id r = some v) :
    r = result id ∧ ∀ call,
      Get call h id doneKey (.object id) h.nodes.length (.normal (flag false),h) ∧
      Get call h id valueKey (.object id) h.nodes.length (.normal v,h) := by
  obtain ⟨_,eq,rest⟩ := unpack ok
  obtain ⟨done,read,rest⟩ := unpack rest
  cases done with
  | primitive d =>
    cases d with
    | flag b =>
      cases b with
      | false => exact ⟨of_decide_eq_true (guarded eq),fun c =>
          ⟨Indexed.get_data read c,Indexed.get_data rest c⟩⟩
      | true => cases rest
    | _ => cases rest
  | _ => cases rest
end JsProof.Test262.AsyncIteratorClose
