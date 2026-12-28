import Test262AsyncIteratorCopyAdapter

/-!
The array-like branch awaits individual values. The iterator branch
awaits the adapter result. In either case the caller receives the
public promise before any reaction can run. Promise 0 belongs to
Array.fromAsync, promise 1 to the async test function. In reaction
values object 0 names the sole destination in the heap. Iterator result
tokens use id + 5, a disjoint range.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorCopy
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
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)

open AsyncFromSync (Payload Wrapper)

inductive Handler where
  | next (k : Nat)
  | element (k : Nat)
  | compare
  | notify

structure ClientState where
  ready : Ready
  compared : Bool := false
  calls : List (List Async.Value) := []

abbrev World := AsyncFromSync.Machine Handler ClientState
abbrev Job := AsyncFromSync.Job Handler
def delivered := Async.Outcome.fulfilled (.object 0)
def success := Async.Outcome.fulfilled (.scalar .undef)

theorem separate (id : Nat) (x : Payload) (done : Bool) :
    (AsyncFromSync.Result.item x done).outcome id ≠ delivered := by
  intro e;cases e

def withHeap (s : World) (h : Memory) : World :=
  {s with extra:={s.extra with ready:={s.extra.ready with heap:=h}}}

def listen (s : World) (src dst : Nat) (k : Handler) : Option World := do
  let tasks ← s.tasks.subscribe src (.client src dst k)
  return {s with tasks}

def awaitValue (s : World) (k : Nat) (x : Item) : Option World := do
  let src := s.tasks.fresh
  let t ← s.tasks.alloc.settle src (.fulfilled x.value.value)
  listen {s with tasks:=t} src 0 (.element k)

theorem await_fifo (s : World) (k : Nat) (x : Item) :
    let o := Async.Outcome.fulfilled x.value.value
    let id := s.tasks.fresh
    ∃ t, awaitValue s k x = some t ∧ t.extra = s.extra ∧
      t.tasks.queue = s.tasks.queue ++ [(.client id 0 (.element k),o)] ∧
      t.tasks.lookup id = some (.settled o) := by
  let tasks := s.tasks.alloc.notify s.tasks.fresh [] (.fulfilled x.value.value)
  have settled : tasks.lookup s.tasks.fresh = some (.settled (.fulfilled x.value.value)) :=
    s.tasks.alloc.put_here _ _
  apply Exists.intro ({s with tasks:={tasks with
    queue:=tasks.queue ++ [(.client s.tasks.fresh 0 (.element k),.fulfilled x.value.value)]
    unhandled:=tasks.unhandled.erase s.tasks.fresh}})
  refine ⟨repack (Async.State.settle_pending s.tasks.allocated _ x.value.fulfillable)
    (repack (Async.State.subscribe_settled settled _) rfl),rfl,?_,settled⟩
  change (s.tasks.queue ++ []) ++ _ = _
  rw [List.append_nil]

def submit (s : World) (k : Nat) (x : Item) (done : Bool) : Option World := do
  let (id,t) ← s.submit request (plan x done)
  listen t id 0 (.next k)

def finish (s : World) (k : Nat) : Option World := do
  let r := s.extra.ready
  let (.normal (),h) ← ArrayFrom.arrayLength r.heap r.target k | none
  (withHeap s h).settle 0 delivered

def pull (s : World) (k : Nat) : Option World := do
  let r := s.extra.ready
  match r.route with
  | .sync i fn =>
    guard (k < ArraySearch.limit)
    let (done,x,t) ← nextSync r.heap i fn r.promises
    submit (withHeap s t) k x done
  | .indexed i length =>
    if k < length then
      let value ← Indexed.read r.heap i (indexKey k)
      awaitValue s k (← convert r.promises value)
    else finish s k

def writeNext (s : World) (k : Nat) (d : Datum) : Option World := do
  let r := s.extra.ready
  let (.normal (),h) ← ArrayFrom.arrayDefine r.heap r.target k (.primitive d) | none
  pull (withHeap s h) (k+1)

theorem captured {s : World} {i n}
    (saved : s.extra.ready.route = .indexed i n) :
    pull s n = finish s n := by
  unfold pull;dsimp only;rw [saved];dsimp only;rw [ite_eq_right (Nat.lt_irrefl n)]

theorem ordered {s u : World} {k d} (ok : writeNext s k d = some u) :
    ∃ t, ArrayFrom.arrayDefine s.extra.ready.heap s.extra.ready.target k (.primitive d) =
        some (.normal (),t) ∧ pull (withHeap s t) (k+1) = some u := by
  obtain ⟨⟨out,t⟩,wrote,next⟩ := unpack ok
  cases out with
  | normal a => cases a;exact ⟨t,wrote,next⟩
  | _ => cases next
end JsProof.Test262.AsyncIteratorCopy
