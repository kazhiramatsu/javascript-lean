import Test262AsyncIteratorMapPull

/-!
The indexed async mapper returns Promise.resolve(product). The
outer async capability first adopts that native promise, then resumes
the observer awaiting the mapper result. A returned thenable instead
calls its own resolve parameter in a separate job.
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

def adopt (s : World) (dst k n : Nat) : Option World := do
  let (outer,t) := allocate s
  let (inner,t) ← fulfilled t (.fulfilled (scalar n))
  waitOn (establish t inner outer) outer dst (.step (.projected k n))

def method := IteratorCells.Id.throwFn

def callback := plain.put thenKey (.fresh (.object method))

def invoke (s : World) (receiver fn id n : Nat) (out : Async.Outcome) :
    Option World := do
  guard (decide (out = unit ∧ fn = method))
  let o ← (state s).ready.heap.node receiver
  guard (decide (o.own thenKey = some (.fresh (.object method))))
  let t := changeState s {state s with count:=(state s).count+1}
  t.settle id (.fulfilled (scalar n))

def install (s : World) (id n : Nat) : Option World := do
  let (i,h) := (state s).ready.heap.allocate callback
  let .object fn ← Indexed.read h i thenKey | none
  let t := withHeap s h
  let job : Job := (.client fn id (.step (.thenable i n)),unit)
  return {t with tasks:={t.tasks with queue:=t.tasks.queue ++ [job]}}

def capture (s : World) (dst k n : Nat) : Option World := do
  let (id,t) := allocate s
  let t ← install t id n
  waitOn t id dst (.step (.projected k n))

def apply (s : World) (dst k n : Nat) (x : Async.Value) : Option World := do
  guard (decide (x = scalar n))
  match (state s).mapper with
  | .absent => write s dst k (ArrayFrom.index n)
  | .thenable _ => capture s dst k n
  | .index isAsync =>
    let y ← multiply n k x
    if isAsync then adopt s dst k y else defer s dst (.projected k y) y

def insert (s : World) (dst k : Nat) : Option World := do
  let .absent := (state s).mapper | none
  let some id := (state s).saved | none
  let some (.settled (.fulfilled (.object 0))) := s.tasks.lookup id | none
  write s dst k (.object prom)

def respond (s : World) (src dst k : Nat) (out : Async.Outcome) :
    Option World := do
  let .item value done ← s.answer src out | none
  if done then return ← finish s dst k
  match value with
  | .num x => apply s dst k x value.value
  | .saved => insert s dst k
  | _ => none

variable {s t : World} {receiver fn id n src dst k : Nat} {out : Async.Outcome}

theorem invokes_once (ok : invoke s receiver fn id n out = some t) :
    out = unit ∧ fn = method ∧
      ∃ o, (state s).ready.heap.node receiver = some o ∧
         o.own thenKey = some (.fresh (.object method)) ∧ (state t).count = (state s).count+1 ∧
         s.tasks.settle id (.fulfilled (scalar n)) = some t.tasks := by
  obtain ⟨_,test,ok⟩ := unpack ok
  obtain ⟨o,node,ok⟩ := unpack ok
  obtain ⟨_,own,ok⟩ := unpack ok
  obtain ⟨_,settled,ok⟩ := unpack ok
  cases ok
  obtain ⟨o0,fn0⟩ := of_decide_eq_true (guarded test)
  exact ⟨o0,fn0,o,node,of_decide_eq_true (guarded own),rfl,settled⟩

theorem no_await_input (saved : s.answer src out = some (.item .saved false)) :
    respond s src dst k out = insert s dst k := by
  unfold respond;rw [saved];rfl

theorem reference_written (ok : insert s dst k = some t) :
    ∃ cap h, (state s).saved = some cap ∧ s.tasks.lookup cap = some (.settled contained) ∧
       ArrayFrom.arrayDefine (state s).ready.heap (state s).ready.target k (.object prom) =
         some (.normal (),h) ∧ pull (withHeap s h) dst (k+1) = some t := by
  unfold insert at ok
  split at ok
  · split at ok
    · next cap saved =>
      split at ok
      · next looked =>
        obtain ⟨h,write,ran⟩ := before_next ok
        exact ⟨cap,h,saved,looked,write,ran⟩
      · cases ok
    · cases ok
  · cases ok
end JsProof.Test262.AsyncIteratorMap
