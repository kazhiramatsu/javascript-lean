import Test262AsyncIteratorCopyWatch

/-!
The first request must run to its wrapper pause. It snapshots
both value and done. Await on the pending adapter result adds no
inline work and edits to the array cannot revise that first request.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.AsyncIteratorCopy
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
open IteratorCells.Id (root source iterProto arrayProto stringProto arrayIter stringIter)
open IteratorCells (plain)

open AsyncFromSync (Payload Wrapper)

private def armed (s : World) (x : Item) : World :=
  let id := s.tasks.fresh
  let l := s.log ++ [.submit id request]
  let l := l ++ [.operation (.call request)]
  let l := l ++ [.operation .readDone]
  let l := l ++ [.operation .readValue]
  let l := l ++ [.operation (.promiseResolve x.wrapper)]
  {s with active:=some id,tasks:=s.tasks.alloc,log:=l}

def continuation (s : World) (x : Item) (done : Bool) : Job :=
  let id := s.tasks.fresh
  let saved := AsyncFromSync.Result.item x.value done
  (.resume id (id+1) (.wrapper saved) ⟨[],saved⟩,.fulfilled x.value.value)

private def stage (s : World) (x : Item) (done : Bool) : World :=
  let t := armed s x
  {t with log:=t.log ++ [.operation (.pause (.wrapper (.item x.value done)))]}

variable {s t : World} {k : Nat} {x : Item} {done : Bool}

private theorem prepared (hit : s.active = none) :
    s.submit request (plan x done) = (do
      let id := s.tasks.fresh
      let saved := AsyncFromSync.Result.item x.value done
      let t ← (stage s x done).suspend id (.wrapper saved) ⟨[],saved⟩
      return (id,t)) := by
  rw [events,AsyncFromSync.Machine.submit,hit]
  rfl

theorem paused (ok : submit s k x done = some t) :
    t.extra = s.extra ∧ t.active = some s.tasks.fresh ∧
    t.tasks.queue = s.tasks.queue ++ [continuation s x done] ∧
    t.tasks.lookup s.tasks.fresh =
      some (.pending [.client s.tasks.fresh 0 (.next k)]) := by
  obtain ⟨⟨id,u⟩,send,watch⟩ := unpack ok
  cases active : s.active with
  | some a =>
    rw [AsyncFromSync.no_concurrent _ _ _ _ active] at send
    cases send
  | none =>
    rw [prepared active] at send
    obtain ⟨r,suspended,pair⟩ := unpack send
    cases pair
    let v := stage s x done
    let a := s.tasks.fresh
    let b := a+1
    let saved := AsyncFromSync.Result.item x.value done
    let w := AsyncFromSync.Wait.wrapper saved
    let resolved := v.tasks.alloc.notify b [] (w.outcome b)
    have address : v.tasks.lookup a = some (.pending []) := s.tasks.allocated
    have disjoint : b ≠ a := Nat.succ_ne_self _
    have pending : resolved.lookup a = some (.pending []) :=
      (Async.State.notify_preserves _ _ _ _ _ disjoint).trans
        ((Async.State.alloc_preserves _ _ (Nat.lt_succ_self _)).trans address)
    have outcome := Async.State.settle_pending v.tasks.allocated (w.outcome b) (w.supported b)
    have after : resolved.lookup b = some (.settled (w.outcome b)) :=
      v.tasks.alloc.put_here _ _
    have wrapper := Async.State.subscribe_settled after
      (.resume a b w ⟨[],saved⟩)
    unfold AsyncFromSync.Machine.suspend at suspended
    obtain ⟨_,hit,rest⟩ := unpack suspended
    cases Option.some.inj (hit.symm.trans outcome)
    obtain ⟨_,got,rest⟩ := unpack rest
    cases Option.some.inj (got.symm.trans wrapper)
    cases rest
    obtain ⟨_,observed,eq⟩ := unpack watch
    have pending' := Async.State.subscribe_pending
      (s:={resolved with queue:=resolved.queue ++ [continuation s x done]
                         unhandled:=resolved.unhandled.erase b}) pending (.client a 0 (.next k))
    cases Option.some.inj (observed.symm.trans pending')
    cases eq
    refine ⟨rfl,rfl,?_,Async.State.put_here _ _ _⟩
    change (s.tasks.queue ++ []) ++ _ = _
    rw [List.append_nil]
end JsProof.Test262.AsyncIteratorCopy
