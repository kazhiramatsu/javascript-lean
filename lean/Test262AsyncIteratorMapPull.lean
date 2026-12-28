import Test262AsyncIteratorMapRequest

/-!
One public promise, one worker, no concurrent next requests. Array-
like values await a primitive or a recorded fulfilled native promise.
A real asynchronous iterator instead awaits only the next result.
The destination receives an own data property before advancing.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorMap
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
open AsyncIteratorReject (Parts)
open AsyncIteratorReject.Assertion (allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach establish)
open AsyncIteratorCopy (Item request asyncKey Cell Entries)

inductive Event where
  | fetched (k n : Nat)
  | answer (k : Nat)
  | projected (k n : Nat)
  | thenable (receiver n : Nat)
  | compare (check : Check)

structure Trace where
  ready : Ready
  mapper : Mapper
  saved : Option Nat := none
  count : Nat := 0
  compared : Bool := false

abbrev Handler := AsyncIteratorReject.Assertion.Handler Unit Event
abbrev World := AsyncIteratorReject.Assertion.World Unit Event Trace
abbrev Job := AsyncFromSync.Job Handler

def delivered := Async.Outcome.fulfilled (.object 1)
def contained := Async.Outcome.fulfilled (.object 0)
def unit := AsyncIteratorReject.Assertion.unit
def thenKey := key "then"

def changeState (s : World) (extra : Trace) : World := {s with extra:={s.extra with state:=extra}}
def state (s : World) := s.extra.state
def withReady (s : World) (r : Ready) := changeState s {state s with ready:=r}
def withHeap (s : World) (h : Memory) := withReady s {(state s).ready with heap:=h}

def fulfilled (s : World) (value : Async.Outcome) : Option (Nat × World) := do
  let (src,t) := allocate s
  return (src,← t.settle src value)

def defer (s : World) (dst : Nat) (event : Event) (n : Nat) : Option World := do
  let (id,t) ← fulfilled s (.fulfilled (scalar n))
  waitOn t id dst (.step event)

def finish (s : World) (dst k : Nat) : Option World := do
  let r := (state s).ready
  let (.normal (),h) ← ArrayFrom.arrayLength r.heap r.target k | none
  let .primitive .undef ← Indexed.read h r.target thenKey | none
  (withHeap s h).settle dst delivered

def pull (s : World) (dst k : Nat) : Option World := do
  let r := (state s).ready
  match r.way with
  | .indexed i n promises =>
    if k < n then
      let v ← Indexed.read r.heap i (indexKey k)
      let ⟨.num x,_⟩ ← AsyncIteratorCopy.convert promises v | none
      defer s dst (.fetched k x) x
    else finish s dst k
  | .iterable fn g =>
    guard (decide (fn = next ∧ k < ArraySearch.limit))
    let (step,h,gen) ← g.advance s.phase r.heap
    let u := withReady s {r with heap:=h,way:=.iterable fn gen}
    let (id,t) ← u.submit request step
    waitOn t id dst (.step (.answer k))

def write (s : World) (dst k : Nat) (v : V) : Option World := do
  let r := (state s).ready
  let (.normal (),h) ← ArrayFrom.arrayDefine r.heap r.target k v | none
  pull (withHeap s h) dst (k+1)

variable {s t : World} {dst k : Nat}

theorem exact_length {i n ps} (captured : (state s).ready.way = .indexed i n ps) :
    pull s dst n = finish s dst n := by
  unfold pull;dsimp only;rw [captured];dsimp only;rw [ite_eq_right (Nat.lt_irrefl n)]

theorem only_in_range {i n ps} (captured : (state s).ready.way = .indexed i n ps)
    (more : k < n) (ok : pull s dst k = some t) :
    ∃ v x native, Indexed.read (state s).ready.heap i (indexKey k) = some v ∧
      AsyncIteratorCopy.convert ps v = some ⟨.num x,native⟩ ∧
      defer s dst (.fetched k x) x = some t := by
  unfold pull at ok;dsimp only at ok;rw [captured] at ok;dsimp only at ok
  rw [ite_eq_left more] at ok
  obtain ⟨v,read,ok⟩ := unpack ok
  obtain ⟨⟨x,b⟩,entry,ok⟩ := unpack ok
  cases x with
  | num n => exact ⟨v,n,b,read,entry,ok⟩
  | _ => cases ok

theorem before_next {v} (ok : write s dst k v = some t) :
    ∃ h, ArrayFrom.arrayDefine (state s).ready.heap (state s).ready.target k v =
      some (.normal (),h) ∧ pull (withHeap s h) dst (k+1) = some t := by
  obtain ⟨⟨c,h⟩,created,continued⟩ := unpack ok
  cases c with
  | normal u => cases u;exact ⟨h,created,continued⟩
  | _ => cases continued

theorem waits (s : World) (dst n : Nat) (event : Event) :
    let out := Async.Outcome.fulfilled (scalar n)
    let id := s.tasks.fresh
    ∃ t, defer s dst event n = some t ∧ state t = state s ∧
      t.tasks.queue = s.tasks.queue ++ [(.client id dst (.step event),out)] := by
  let tasks := s.tasks.alloc.notify s.tasks.fresh [] (.fulfilled (scalar n))
  have hit : tasks.lookup s.tasks.fresh = some (.settled (.fulfilled (scalar n))) :=
    s.tasks.alloc.put_here _ _
  apply Exists.intro ({s with tasks:={tasks with
    queue:=tasks.queue ++ [(.client s.tasks.fresh dst (.step event),.fulfilled (scalar n))]
    unhandled:=tasks.unhandled.erase s.tasks.fresh}})
  have ready : fulfilled s (.fulfilled (scalar n)) =
      some (s.tasks.fresh,{s with tasks}) :=
    repack (repack (Async.State.settle_pending s.tasks.allocated (.fulfilled (scalar n)) rfl) rfl) rfl
  refine ⟨repack ready
    (repack (Async.State.subscribe_settled hit _) rfl),rfl,?_⟩
  change (s.tasks.queue ++ []) ++ _ = _
  rw [List.append_nil]
end JsProof.Test262.AsyncIteratorMap
