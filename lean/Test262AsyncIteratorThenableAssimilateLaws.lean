import Test262AsyncIteratorThenableAssimilate

/-!
A pending capability and a single queued thenable job are created
without calling user code. Once invoked, the callback consumes the
paired capability and reactions are queued in registration order.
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

variable {s t : World} {a : Active} {x : V} {id : Nat} {body : Body}

theorem delayed (ok : enqueue s a x = some (id,t)) :
    ∃ b, a.request.source.behavior = some b ∧
      x = .object actor ∧ Indexed.read a.heap actor thenKey = some (.object thenMethod) ∧
      id = s.tasks.fresh ∧ t.tasks.lookup id = some (.pending []) ∧
      t.tasks.queue = s.tasks.queue ++ [job id b] ∧
      t.extra.state.current = s.extra.state.current ∧
      t.extra.state.fetched = s.extra.state.fetched+1 ∧
      t.extra.state.invoked = s.extra.state.invoked ∧ t.extra.state.counter = s.extra.state.counter := by
  cases x with
  | object i =>
    obtain ⟨_,guardI,rest⟩ := unpack ok
    cases of_decide_eq_true (guarded guardI)
    obtain ⟨fn,read,rest⟩ := unpack rest
    cases fn with
    | object j =>
      obtain ⟨_,guardJ,rest⟩ := unpack rest
      have eq := of_decide_eq_true (guarded guardJ)
      obtain ⟨b,source,rest⟩ := unpack rest
      cases rest
      subst j
      exact ⟨b,source,rfl,read,rfl,s.tasks.allocated,rfl,rfl,rfl,rfl,rfl⟩
    | _ => cases rest
  | _ => cases ok

def Body.result : Body → Async.Outcome
  | .resolve => .fulfilled expected
  | .reject | .raise => thrown
  | .rejectUndefined => emptyThrow

theorem Body.supported (b : Body) : b.result.supported = true := by cases b <;> rfl

theorem action_is_settlement (ok : action s a id body = some t) :
    s.settle id body.result = some t := by
  cases body with
  | resolve =>
    obtain ⟨d,_,hit⟩ := unpack ok
    cases d with
    | primitive v =>
      cases v with
      | undef => exact hit
      | _ => cases hit
    | _ => cases hit
  | _ => exact ok

theorem invoked {ks} (pending : s.tasks.lookup id = some (.pending ks))
    (ok : invoke s id thenMethod (.object actor) (pair id) body = some t) :
    ∃ r, s.extra.state.current = some r ∧ t.extra = (triggered s r).extra ∧
      t.tasks.lookup id = some (.settled body.result) ∧
      t.tasks.queue = s.tasks.queue ++ Async.jobs ks body.result ∧
      t.extra.state.invoked = s.extra.state.invoked+1 := by
  obtain ⟨_,_,rest⟩ := unpack ok
  cases h : s.extra.state.current with
  | none => rw [h] at rest;cases rest
  | some r =>
    rw [h] at rest
    have actual := action_is_settlement (s:=triggered s r) (a:=r) (id:=id) (body:=body) rest
    obtain ⟨tasks,hit,actual⟩ := unpack actual
    cases actual
    change s.tasks.settle id body.result = _ at hit
    rw [Async.State.settle_pending pending body.result body.supported] at hit
    cases hit
    exact ⟨r,rfl,rfl,s.tasks.put_here _ _,rfl,rfl⟩
end JsProof.Test262.AsyncIteratorThenable
