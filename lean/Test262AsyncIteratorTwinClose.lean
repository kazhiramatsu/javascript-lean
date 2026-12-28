import Test262AsyncIteratorTwinLaunch

/-!
Only the second mapper throws. AsyncIteratorClose acquires the
synchronous iterator's absent return and awaits the wrapper result.
Rejection preserves the identity of the allocated Test262Error.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorTwin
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
open IteratorCells.Id (mapFn control next)
open Assignments (ascii)
open AsyncIteratorCopy (Ready)
open AsyncIteratorReject.Assertion (Constructor Case allocate waitOn attach unit)
open AsyncIteratorClose (leaving leaveRequest)
open Assignment.Closing (returnKey)

def delivered (side : Which) := Async.Outcome.fulfilled (.object (match side with
  | .first => 0
  | .second => 1))

def finish (s : World) (side : Which) (a : Lane) (k : Nat) : Option World := do
  let r := a.ready
  let (.normal (),h) ← ArrayFrom.arrayLength r.heap r.target k | none
  let .primitive .undef ← Indexed.read h r.target (key "then") | none
  (store s side (a.withHeap h)).settle a.dst (delivered side)

def append (s : World) (a : Lane) (k : Nat) (v : V) : Option World := do
  let r := a.ready
  let (.normal (),h) ← ArrayFrom.arrayDefine r.heap r.target k v | none
  pull s .first (a.withHeap h) (k+1)

def leave (s : World) (a : Lane) (thrown : Async.Value) : Option World := do
  let .sync i _ := a.ready.route | none
  let .primitive .undef ← Indexed.read a.ready.heap i returnKey | none
  let (id,u) ← s.submit leaveRequest (leaving .absent)
  waitOn u id a.dst (.step (.closed thrown))

def throwing (s : World) (a : Lane) (k : Nat) (value : V) : Option World := do
  guard (!(pool s).closing && (pool s).calls.isEmpty)
  let (.throwValue (.object i),h) := IteratorCells.thrown a.ready.heap | none
  let t := store s .second (a.withHeap h)
  let args := [value,ArrayFrom.index k]
  let p := pool t
  let u := update t {p with calls:=p.calls ++ [args],closing:=true}
  leave u (a.withHeap h) (.testError i)

def closeResult (s : World) (dst : Nat) (reason : Async.Value) (_inner : Async.Outcome) :=
  (update s {pool s with resumed:=true}).settle dst (.rejected reason)

def act (s : World) (src dst : Nat) (event : Event) (out : Async.Outcome) : Option World := do
  match event with
  | .answer side k =>
    let a ← slot s side
    guard (decide (a.dst = dst ∧ a.waiting = none))
    let .item x done ← s.answer src out | none
    if done then return ← finish s side a k
    let .scalar d := x.value | none
    match side with
    | .first => append s a k (.primitive d)
    | .second => throwing s a k (.primitive d)
  | .closed original => closeResult s dst original out

variable {s t : World} {a : Lane} {k dst : Nat} {v : V}

theorem advanced (ok : append s a k v = some t) :
    ∃ h, ArrayFrom.arrayDefine a.ready.heap a.ready.target k v = some (.normal (),h) ∧
      pull s .first (a.withHeap h) (k+1) = some t := by
  obtain ⟨⟨out,h⟩,made,ok⟩ := unpack ok
  cases out with
  | normal a => cases a;exact ⟨_,made,ok⟩
  | _ => cases ok

theorem closed {reason} (ok : leave s a reason = some t) :
    ∃ i fn id u, a.ready.route = .sync i fn ∧
      (∀ call, Get call a.ready.heap i returnKey (.object i) a.ready.heap.nodes.length
        (.normal .undef,a.ready.heap)) ∧
      s.submit leaveRequest ⟨[.get .leave],.item .undef true⟩ = some (id,u) ∧
      waitOn u id a.dst (.step (.closed reason)) = some t := by
  unfold leave at ok
  split at ok
  · next it fn route =>
    obtain ⟨x,lookup,ok⟩ := unpack ok
    cases x with
    | primitive d =>
      cases d with
      | undef =>
        obtain ⟨⟨id,u⟩,sent,ok⟩ := unpack ok
        rw [AsyncIteratorClose.no_return] at sent
        exact ⟨_,_,_,_,route,Indexed.get_data lookup,sent,ok⟩
      | _ => cases ok
    | _ => cases ok
  · cases ok

theorem preexisting_throw (s : World) (dst : Nat) (original : Async.Value)
    (a b : Async.Outcome) :
    closeResult s dst original a = closeResult s dst original b := rfl

theorem preserved {reason inner reactions}
    (waiting : s.tasks.lookup dst = some (.pending reactions))
    (ok : closeResult s dst reason inner = some t) :
    t.tasks.lookup dst = some (.settled (.rejected reason)) ∧ (pool t).resumed = true ∧
    t.tasks.queue = s.tasks.queue ++ Async.jobs reactions (.rejected reason) := by
  have done := Async.State.settle_pending waiting (.rejected reason) rfl
  obtain ⟨_,hit,ok⟩ := unpack ok
  cases Option.some.inj (hit.symm.trans done)
  cases ok
  exact ⟨Async.State.put_here _ _ _,rfl,rfl⟩
end JsProof.Test262.AsyncIteratorTwin
