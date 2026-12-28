import Test262AsyncIteratorWaitRead

/-!
The original .then listener is registered before the counter loop.
The resolver is not available until return is called. Calling it
enqueues the close continuation. The assertion subscribes to the
same public promise after this resolution and before its rejection.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorWait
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
open AsyncIteratorCopy (Cell Item)

open AsyncIteratorClose (World Event Attempt Trace)
open AsyncIteratorReject.Assertion (establish attach transfer)

open AsyncIteratorClose (ready replace)
open AsyncIteratorReject.Assertion (unit)

def main := 0
def subject := 1
def zero := Async.Outcome.fulfilled (.scalar (.number .posZero))

def pending (s : World) (i : Nat) : Bool :=
  match s.tasks.lookup i with
  | some (.pending _) => true
  | _ => false

def gate (s : World) : Option Nat := do
  let some slot := s.extra.state.pending | none
  guard (!s.extra.state.notified && !s.extra.state.resumed &&
    pending s subject && pending s slot && decide (slot < s.tasks.fresh))
  return slot

def watch (s : World) (expected : Constructor) : Option World := do
  let (assertion,s) := allocate s
  let (carrier,s) := allocate s
  let t ← attach s subject (.carrier carrier)
  let (checked,u) ← t.link carrier (.observe subject expected)
  waitOn (establish u checked assertion) assertion main (.after [])

def release (s : World) (expected : Constructor) : Option World := do
  let slot ← gate s
  let u ← s.settle slot (.fulfilled (.object 4096))
  watch u expected

def tick (s : World) (remaining : Nat) := ready s zero main (.tick remaining)

def handle (expected : Constructor) (s : World) (src dst : Nat) (k : Event)
    (out : Async.Outcome) : Option World := do
  match k with
  | .tick n =>
    guard (dst = main ∧ out = zero)
    match n with
    | 0 => release s expected
    | n+1 => tick s n
  | .mark =>
    guard (src = subject)
    let u := replace s {s.extra.state with notified:=true}
    u.settle dst unit
  | _ => AsyncIteratorClose.resume s src dst k out

def after (s : World) : Option World := do
  guard s.extra.state.notified
  AsyncIteratorClose.after s

def Program.model (p : Program) : AsyncIteratorReject.Assertion.Model Attempt Event Trace :=
  {AsyncIteratorClose.model with step:=handle p.expected,after}

def Program.start (p : Program) : Option World := do
  let (main,s) := allocate {extra:={state:={}}}
  let (id,s) := allocate s
  let t ← AsyncIteratorClose.launch s id p.attempt
  let t ← attach t id (.step .mark)
  let n+1 := p.count | none
  let u ← tick t n
  attach u main .report

def Program.engine (p : Program) := AsyncFromSync.engine (AsyncIteratorReject.Assertion.handle p.model)

theorem is_pending {s : World} {i} (ok : pending s i = true) :
    ∃ ks, s.tasks.lookup i = some (.pending ks) := by
  unfold pending at ok
  split at ok
  · next ks hit => exact ⟨ks,hit⟩
  · cases ok

theorem checkpoint {s : World} {slot} (ok : gate s = some slot) :
    s.extra.state.pending = some slot ∧ s.extra.state.notified = false ∧
    s.extra.state.resumed = false ∧ slot < s.tasks.fresh ∧
    (∃ ks, s.tasks.lookup subject = some (.pending ks)) ∧
    (∃ subs, s.tasks.lookup slot = some (.pending subs)) := by
  unfold gate at ok
  split at ok
  · next n saved =>
    obtain ⟨_,test,rest⟩ := unpack ok
    cases rest
    have yes := guarded test
    repeat rw [Bool.and_eq_true] at yes
    obtain ⟨⟨⟨⟨before,still⟩,pub⟩,resolver⟩,small⟩ := yes
    rw [Bool.not_eq_true'] at before still
    exact ⟨saved,before,still,
      of_decide_eq_true small,is_pending pub,is_pending resolver⟩
  · cases ok

theorem queues_release {s t : World} {expected}
    (ran : release s expected = some t) :
    ∃ slot ks, ∃ u : World, gate s = some slot ∧ s.tasks.lookup slot = some (.pending ks) ∧
      u.tasks.queue = s.tasks.queue ++ Async.jobs ks (.fulfilled (.object 4096)) ∧
      watch u expected = some t := by
  obtain ⟨slot,hit,rest⟩ := unpack ran
  obtain ⟨_,_,_,_,_,ks,waiting⟩ := checkpoint hit
  obtain ⟨u,settled,done⟩ := unpack rest
  obtain ⟨_,notified,eq⟩ := unpack settled
  cases Option.some.inj (notified.symm.trans
    (Async.State.settle_pending waiting (.fulfilled (.object 4096)) rfl))
  cases eq
  exact ⟨_,_,_,hit,waiting,rfl,done⟩
end JsProof.Test262.AsyncIteratorWait
