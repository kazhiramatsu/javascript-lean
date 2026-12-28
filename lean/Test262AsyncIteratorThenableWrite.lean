import Test262AsyncIteratorThenableBridge

/-!
The sole value admitted for a successful array is the very same
fresh ordinary object that was passed to resolve. The identity arrow
returns that value or an already fulfilled native promise. Both wait
for a reaction. A throwing ordinary arrow has no such extra turn.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorThenable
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
open AsyncIteratorReject.Assertion (Constructor Placement Case allocate waitOn)
open AsyncFromSync (Payload)
open AsyncIteratorReject.Assertion (attach)

def finish (s : World) (dst : Nat) (a : Active) : Option World := do
  let (.normal (),h) ← ArrayFrom.arrayLength a.heap a.target 1 | none
  let .primitive .undef ← Indexed.read h a.target thenKey | none
  (store s {a with heap:=h}).settle dst delivered

def last (s : World) (dst : Nat) (a : Active) : Option World := do
  match a.route with
  | .element _ => finish s dst a
  | .iterator i fn =>
    let (true,x,h) ← AsyncIteratorCopy.nextSync a.heap i fn [] | none
    let t := store s {a with heap:=h}
    let (id,u) ← t.submit AsyncIteratorCopy.request (AsyncIteratorCopy.plan x true)
    waitOn u id dst (.step .finish)
  | .generated _ => none

def write (s : World) (dst : Nat) (a : Active) (value : Async.Value) : Option World := do
  guard (decide (value = expected))
  let (.normal (),h) ← ArrayFrom.arrayDefine a.heap a.target 0 (.object expectedObject) | none
  last s dst {a with heap:=h}

def mapped (s : World) (dst : Nat) (out : Async.Outcome) : Option World := do
  let (id,t) ← settled s out
  waitOn t id dst (.step .mapped)

def consume (s : World) (dst : Nat) (x : Async.Value) : Option World := do
  let a ← s.extra.state.current
  match a.request.mapper with
  | .absent => write s dst a x
  | .identity _ =>
    guard (decide (x = expected))
    let .primitive .undef ← Indexed.read a.heap expectedObject thenKey | none
    mapped s dst (.fulfilled x)
  | .raise isAsync =>
    let .element _ := a.route | none
    if isAsync then mapped s dst thrown else s.settle dst thrown

def resumeValue (s : World) (dst : Nat) (done : Bool) (out : Async.Outcome) : Option World := do
  match out with
  | .rejected _ => s.settle dst out
  | .fulfilled x =>
    if done then write s dst (← s.extra.state.current) x else consume s dst x

def resumeNext (s : World) (src dst : Nat) (out : Async.Outcome) : Option World := do
  match ← s.answer src out with
  | .item v false => consume s dst v.value
  | .reject _ => s.settle dst out
  | _ => none

def resumeDone (s : World) (src dst : Nat) (out : Async.Outcome) : Option World := do
  let .item _ true ← s.answer src out | none
  finish s dst (← s.extra.state.current)

variable {s t : World} {src dst : Nat} {a : Active}

theorem write_first {x : Async.Value} (ok : write s dst a x = some t) :
    x = expected ∧ ∃ h, ArrayFrom.arrayDefine a.heap a.target 0 (.object expectedObject) =
      some (.normal (),h) ∧ last s dst {a with heap:=h} = some t := by
  obtain ⟨_,test,ok⟩ := unpack ok
  refine ⟨of_decide_eq_true (guarded test),?_⟩
  obtain ⟨⟨r,h⟩,created,rest⟩ := unpack ok
  cases r with
  | normal u => cases u;exact ⟨_,created,rest⟩
  | _ => cases rest

theorem propagated {out reason} (ok : s.answer src out = some (.reject reason)) :
    resumeNext s src dst out = s.settle dst out := by
  unfold resumeNext;rw [ok];rfl

theorem sync_error_now {i} (present : s.extra.state.current = some a)
    (route : a.route = .element i) (sync : a.request.mapper = .raise false) (x : Async.Value) :
    consume s dst x = s.settle dst thrown := by
  unfold consume;rw [present];simp only [Option.bind_eq_bind,Option.bind];rw [sync];dsimp only;rw [route];rfl

theorem async_error_later {i} (present : s.extra.state.current = some a)
    (route : a.route = .element i) (async : a.request.mapper = .raise true) (x : Async.Value) :
    consume s dst x = mapped s dst thrown := by
  unfold consume;rw [present];simp only [Option.bind_eq_bind,Option.bind];rw [async];dsimp only;rw [route];rfl
end JsProof.Test262.AsyncIteratorThenable
