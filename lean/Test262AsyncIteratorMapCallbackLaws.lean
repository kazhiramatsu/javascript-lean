import Test262AsyncIteratorMapCallback

/-!
The callback object and its capability are fresh, and no thenable
counter update can occur in the current turn. Native adoption similarly
queues installation before the mapper's continuation can be delivered.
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

theorem obtained (h : Memory) :
    Indexed.read (h.allocate callback).2 (h.allocate callback).1 thenKey =
      some (.object method) := by
  have len : (h.allocate callback).2.nodes.length = h.nodes.length+1 :=
    List.length_append
  unfold Indexed.read
  rw [len]
  exact repack (search_iff.mp (.own (h.node_allocate callback)
    (plain.own_put thenKey (.fresh (.object method))))) rfl

def registered (s : World) (id n : Nat) : World :=
  let (i,h) := (state s).ready.heap.allocate callback
  let t := withHeap s h
  {t with tasks:={t.tasks with queue:=t.tasks.queue ++ [(.client method id
    (.step (.thenable i n)),unit)]}}

theorem installed (s : World) (id n : Nat) :
    install s id n = some (registered s id n) :=
  repack (obtained (state s).ready.heap) rfl

theorem first_thenable (s : World) (dst k n : Nat) :
    let id := s.tasks.fresh
    let receiver := (state s).ready.heap.nodes.length
    ∃ t, capture s dst k n = some t ∧ (state t).count = (state s).count ∧
      (state s).ready.heap.node receiver = none ∧
      (state t).ready.heap.node receiver = some callback ∧
      t.tasks.queue = s.tasks.queue ++ [(.client method id (.step (.thenable receiver n)),unit)] ∧
      t.tasks.lookup id = some (.pending [.client id dst (.step (.projected k n))]) := by
  let id := s.tasks.fresh
  let u := registered (allocate s).2 id n
  let msg : AsyncFromSync.Message Handler := .client id dst (.step (.projected k n))
  have pending : u.tasks.lookup id = some (.pending []) := s.tasks.allocated
  have listened := Async.State.subscribe_pending pending msg
  apply Exists.intro ({u with tasks:=u.tasks.put id (.pending [msg])})
  exact ⟨repack (installed (allocate s).2 id n) (repack listened rfl),rfl,
    (state s).ready.heap.allocate_fresh callback,(state s).ready.heap.node_allocate callback,
    rfl,u.tasks.put_here _ _⟩

theorem first_install (s : World) (dst k n : Nat) :
    let outer := s.tasks.fresh
    let inner := outer+1
    ∃ t, adopt s dst k n = some t ∧ state t = state s ∧
      t.tasks.queue = s.tasks.queue ++ [(.client inner outer .install,unit)] ∧
      t.tasks.lookup outer = some (.pending [.client outer dst (.step (.projected k n))]) ∧
      t.tasks.lookup inner = some (.settled (.fulfilled (scalar n))) := by
  let outer := s.tasks.fresh
  let inner := outer+1
  let value := Async.Outcome.fulfilled (scalar n)
  let settled := s.tasks.alloc.alloc.notify inner [] value
  have done : fulfilled (allocate s).2 value = some (inner,{s with tasks:=settled}) :=
    repack (repack (Async.State.settle_pending s.tasks.alloc.allocated value rfl) rfl) rfl
  let u := establish {s with tasks:=settled} inner outer
  let msg : AsyncFromSync.Message Handler := .client outer dst (.step (.projected k n))
  have distinct : inner ≠ outer := Nat.succ_ne_self outer
  have pending : u.tasks.lookup outer = some (.pending []) := by
    change settled.lookup outer = _
    rw [Async.State.notify_preserves _ _ _ _ _ distinct,
      Async.State.alloc_preserves _ _ (Nat.lt_succ_self outer)]
    exact s.tasks.allocated
  have listened := Async.State.subscribe_pending pending msg
  apply Exists.intro ({u with tasks:=u.tasks.put outer (.pending [msg])})
  refine ⟨repack done (repack listened rfl),rfl,?_,u.tasks.put_here _ _,?_⟩
  · change (s.tasks.queue ++ []) ++ _ = _
    rw [List.append_nil];rfl
  · change (u.tasks.put outer _).lookup inner = _
    rw [Async.State.put_other _ _ _ _ distinct.symm]
    exact s.tasks.alloc.alloc.put_here _ _
end JsProof.Test262.AsyncIteratorMap
