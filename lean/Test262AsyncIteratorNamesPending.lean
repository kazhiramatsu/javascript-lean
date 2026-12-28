import Test262AsyncIteratorNamesThen

/-!
ECMA-262 (2026) §27.2.2.2. Promise resolution performs Get of then
synchronously and leaves the closure call to a separate job. The
only body in this profile calls the supplied resolve exactly once.
The map function does not observe any other parameter or this.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorNames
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
open AsyncIteratorObserve (checkArray ArrayContents confirmed orFail fieldLabel logId freshLog)
open AsyncIteratorMap (scalar multiply)
open AsyncIteratorReject.Assertion (allocate waitOn attach unit)
open Assignments (ascii)

inductive Event where
  | answer (index : Nat)
  | thenJob (context : Context)
  | projected (index : Nat)
  | compare

structure Trace where
  ready : AsyncIteratorCopy.Ready
  requests : List Nat := []
  completions : List Nat := []
  compared : Bool := false

abbrev Handler := AsyncIteratorReject.Assertion.Handler Unit Event
abbrev World := AsyncIteratorReject.Assertion.World Unit Event Trace
abbrev Job := AsyncFromSync.Job Handler

def state (s : World) := s.extra.state
def update (s : World) (new : Trace) := {s with extra:={s.extra with state:=new}}
def withHeap (s : World) (h : Memory) :=
  update s {state s with ready:={(state s).ready with heap:=h}}

def enqueue (s : World) (c : Context) (fn id : Nat) : World :=
  {s with tasks:={s.tasks with queue:=s.tasks.queue ++ [(.client fn id (.step (.thenJob c)),unit)]}}

def register (s : World) (c : Context) (fn dst : Nat) : Option World := do
  let (id,t) := allocate s
  waitOn (enqueue t c fn id) id dst (.step (.projected c.index))

def capture (s : World) (p : Program) (dst x k : Nat) : Option World := do
  let (c,h) ← mapping (state s).ready.heap p.mapping x k
  let (.normal (.object fn),t) ← getThen c h | none
  guard (decide (fn = c.method))
  let u := withHeap s t
  register (update u {state u with requests:=(state u).requests ++ [k]}) c fn dst

theorem pending (s : World) (c : Context) (fn dst : Nat) :
    let id := s.tasks.fresh
    ∃ u, register s c fn dst = some u ∧ state u = state s ∧
      u.tasks.queue = s.tasks.queue ++ [(.client fn id (.step (.thenJob c)),unit)] ∧
      u.tasks.lookup id = some (.pending [.client id dst (.step (.projected c.index))]) := by
  let id := s.tasks.fresh
  let msg : AsyncFromSync.Message Handler := .client id dst (.step (.projected c.index))
  let t := enqueue (allocate s).2 c fn id
  have allocated : t.tasks.lookup id = some (.pending []) := s.tasks.allocated
  let u := {t with tasks:=t.tasks.put id (.pending [msg])}
  exact ⟨u,repack (Async.State.subscribe_pending allocated msg) rfl,rfl,rfl,t.tasks.put_here _ _⟩

theorem scheduled {s p dst x k t} (ok : capture s p dst x k = some t) :
    let id := s.tasks.fresh
    ∃ c h u, mapping (state s).ready.heap p.mapping x k = some (c,h) ∧
      getThen c h = some (.normal (.object c.method),u) ∧
      t.tasks.queue = s.tasks.queue ++ [(.client c.method id (.step (.thenJob c)),unit)] ∧
      t.tasks.lookup id = some (.pending [.client id dst (.step (.projected k))]) ∧
      (state t).ready.heap = u ∧ (state t).requests = (state s).requests ++ [k] ∧
      (state t).completions = (state s).completions := by
  obtain ⟨⟨c,h⟩,made,ok⟩ := unpack ok
  obtain ⟨⟨out,u⟩,get,ok⟩ := unpack ok
  cases out with
  | normal v =>
    cases v with
    | object fn =>
      obtain ⟨_,eq,ok⟩ := unpack ok
      cases of_decide_eq_true (guarded eq)
      let after := withHeap s u
      let v := update after {state after with requests:=(state after).requests ++ [k]}
      obtain ⟨w,yes,same,queued,subscribed⟩ := pending v c c.method dst
      cases Option.some.inj (yes.symm.trans ok)
      rw [(entry made).2.1] at subscribed
      refine ⟨c,h,u,made,get,queued,subscribed,?_,?_,?_⟩ <;> rw [same] <;> rfl
    | _ => cases ok
  | _ => cases ok

def invoke (p : Program) (s : World) (c : Context) (fn dst : Nat)
    (out : Async.Outcome) : Option World := do
  guard (decide (out = unit ∧ fn = c.method))
  let h ← log (state s).ready.heap c.callName
  let n ← multiply c.argument p.factor (scalar c.argument)
  let t := withHeap s h
  (update t {state t with completions:=(state t).completions ++ [c.index]}).settle
    dst (.fulfilled (scalar n))

theorem resolved {p s c fn dst out t} (ok : invoke p s c fn dst out = some t) :
    out = unit ∧ fn = c.method ∧
      log (state s).ready.heap c.callName = some (state t).ready.heap ∧
      (state t).completions = (state s).completions ++ [c.index] ∧
      s.tasks.settle dst (.fulfilled (scalar (c.argument*p.factor))) = some t.tasks := by
  obtain ⟨_,yes,ok⟩ := unpack ok
  obtain ⟨h,emit,ok⟩ := unpack ok
  obtain ⟨n,productEq,ok⟩ := unpack ok
  obtain ⟨_,settled,ok⟩ := unpack ok
  cases ok
  cases (AsyncIteratorMap.exact_product productEq).1
  obtain ⟨same,method⟩ := of_decide_eq_true (guarded yes)
  exact ⟨same,method,emit,rfl,settled⟩
end JsProof.Test262.AsyncIteratorNames
