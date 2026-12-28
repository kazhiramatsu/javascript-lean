import Test262AsyncIteratorObserveRequest

/-!
Each indexed read precedes the await of that element and is made
against the heap after the preceding destination write. The iterable
path uses the originally captured next, including the final request.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorObserve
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
open AsyncIteratorCopy (Item Cell Entries request asyncKey)
open AsyncFromSync (Payload)
open AsyncIteratorMap (Loop Cursor)
open IteratorCells.Id (mapFn control next)
open Assignments (ascii)

open AsyncIteratorCopy (Handler delivered success)
structure ClientState where
  ready : Ready
  compared : Bool := false
  calls : List (List Async.Value) := []

abbrev World := AsyncFromSync.Machine Handler ClientState
abbrev Job := AsyncFromSync.Job Handler

def withReady (s : World) (r : Ready) := {s with extra:={s.extra with ready:=r}}

def withHeap (s : World) (h : Memory) : World := withReady s {s.extra.ready with heap:=h}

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


def finish (s : World) (k : Nat) : Option World := do
  let r := s.extra.ready
  let (.normal (),h) ← ArrayFrom.arrayLength r.heap r.target k | none
  let .primitive .undef ← Indexed.read h r.target (key "then") | none
  (withHeap s h).settle 0 delivered

def submit (s : World) (k : Nat) (op : AsyncFromSync.Step) : Option World := do
  let (id,t) ← s.submit request op
  listen t id 0 (.next k)

def pull (subject : Subject) (s : World) (k : Nat) : Option World := do
  let r := s.extra.ready
  match r.way with
  | .iterating direct g id fn c =>
    guard (decide (k < ArraySearch.limit ∧ id = generatorId ∧ fn = next))
    let (op,after) ← step direct g c s.phase
    submit (withReady s {r with way:=.iterating direct g id fn after}) k op
  | .indexed length =>
    if k < length then
      let (value,h) ← read subject r.heap (indexKey k)
      awaitValue (withHeap s h) k (← AsyncIteratorCopy.convert r.promises value)
    else finish s k

def write (subject : Subject) (s : World) (k : Nat) (d : Datum) : Option World := do
  let r := s.extra.ready
  let (.normal (),h) ← ArrayFrom.arrayDefine r.heap r.target k (.primitive d) | none
  pull subject (withHeap s h) (k+1)

variable {subject : Subject} {s t : World} {k n : Nat}

theorem ordered {d} (ok : write subject s k d = some t) :
    ∃ h, ArrayFrom.arrayDefine s.extra.ready.heap s.extra.ready.target k (.primitive d) =
        some (.normal (),h) ∧ pull subject (withHeap s h) (k+1) = some t := by
  obtain ⟨⟨out,t⟩,wrote,next⟩ := unpack ok
  cases out with
  | normal a => cases a;exact ⟨t,wrote,next⟩
  | _ => cases next

theorem captured_length (r : s.extra.ready.way = .indexed n) :
    pull subject s n = finish s n := by
  unfold pull;dsimp only;rw [r];dsimp only;rw [ite_eq_right (Nat.lt_irrefl n)]

theorem at_index (r : s.extra.ready.way = .indexed n) (lt : k < n)
    (ok : pull subject s k = some t) :
    ∃ value h x, read subject s.extra.ready.heap (indexKey k) = some (value,h) ∧
      AsyncIteratorCopy.convert s.extra.ready.promises value = some x ∧
      awaitValue (withHeap s h) k x = some t := by
  unfold pull at ok;dsimp only at ok;rw [r] at ok;dsimp only at ok
  rw [ite_eq_left lt] at ok
  obtain ⟨⟨value,h⟩,got,ok⟩ := unpack ok
  obtain ⟨x,xok,ok⟩ := unpack ok
  exact ⟨_,_,_,got,xok,ok⟩
end JsProof.Test262.AsyncIteratorObserve
