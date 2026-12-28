import Test262AsyncIteratorTwinClose

/-!
The first call starts before the second one. The entire assertion
applies to the saved second promise. Neither queued continuation can
resume until the synchronous prefix and the host subscription finish.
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


def model : AsyncIteratorReject.Assertion.Model (List Nat) Event Pool :=
  ⟨{},launch .second,act,some⟩

def dispatch (s : World) : Job → Option World
  | (.resume id src wait tail,out) => resume s id src wait tail out
  | (.client src dst k,out) =>
    AsyncIteratorReject.Assertion.handle model s src dst k out

def engine : Reactions.Engine World Job :=
  ⟨fun s => s.tasks.queue,AsyncFromSync.Machine.pop,dispatch⟩

def Program.assertion (p : Program) : List (Case (List Nat)) :=
  [⟨p.second,.testError,.saved⟩]

def empty : World := {extra:={state:={}}}

def Program.start (p : Program) : Option World := do
  let (main,s) := allocate empty
  let (left,s) := allocate s
  let first ← launch .first s left p.first
  let t ← AsyncIteratorReject.Assertion.drive model first main p.assertion
  attach t main .report

def prefixWorld := (allocate (allocate empty).2).2

theorem started {p : Program} {s} (ok : p.start = some s) :
    ∃ t u, launch .first prefixWorld 1 p.first = some t ∧
      AsyncIteratorReject.Assertion.drive model t 0 p.assertion = some u ∧ attach u 0 .report = some s := by
  obtain ⟨t,first,ok⟩ := unpack ok
  obtain ⟨u,second,ok⟩ := unpack ok
  exact ⟨_,_,first,second,ok⟩

def outcome (s : World) (i : Nat) : Option Async.Outcome :=
  match s.tasks.lookup i with
  | some (.settled x) => some x
  | _ => none

def arrived (p : Program) (s : World) (a : Lane) : Bool :=
  let xs := p.first.map fun n => Datum.number (.ofNat n)
  match a.ready.heap.node a.ready.target with
  | none => false
  | some o =>
    decide (o.own lengthKey = some (Arrays.lengthDesc xs.length true)) &&
    AsyncIteratorCopy.matchesAt o 0 xs && decide (outcome s a.dst = some (delivered .first))

def failed (p : Program) (s : World) (a : Lane) : Bool :=
  match p.second,a.ready.heap.extra.error with
  | x::_,some i =>
    decide ((pool s).calls = [[ArrayFrom.index x,ArrayFrom.index 0]]) &&
    decide (outcome s a.dst = some (.rejected (.testError i)))
  | _,_ => false

def pair (p : Program) (s : World) : Bool :=
  let b := pool s
  match b.first,b.second with
  | some l,some r =>
    decide (l.dst ≠ r.dst ∧ l.id ≠ r.id ∧ l.waiting = none ∧ r.waiting = none) &&
    decide (b.binding = some r.id ∧ b.observations = [l.id,r.id]) &&
    (examine b.heap (.object l.id)).isSome && (examine b.heap (.object r.id)).isSome &&
    arrived p s l && failed p s r
  | _,_ => false

def valid (p : Program) (s : World) :=
  AsyncIteratorReject.Assertion.complete p.assertion s &&
    decide (outcome s 0 = some unit) && (pool s).closing && (pool s).resumed && pair p s
end JsProof.Test262.AsyncIteratorTwin
