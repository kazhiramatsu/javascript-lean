import Test262AsyncIteratorWaitJobs

/-!
Arbitrarily many additional awaits of zero preserve both pending
promises. This is a frame lemma on the queue and the native promise
table. The replay lemma embeds the exact additional jobs into Runs.
The count is only bounded by the parser for individual certificates.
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

abbrev Job := AsyncFromSync.Job (AsyncIteratorReject.Assertion.Handler Attempt Event)
def reaction (src n : Nat) : Job := (.client src main (.step (.tick n)),zero)

variable {s u v t : World} {slot n : Nat}

def spin (s : World) : Nat → Option World
  | 0 => some s
  | n+1 => do spin (← tick s n).pop n

theorem one_tick (idle : s.tasks.queue = []) (ok : tick s n = some u) :
    u.tasks.queue = [reaction s.tasks.fresh n] ∧ u.extra = s.extra ∧
    u.pop.tasks.queue = [] ∧ u.pop.tasks.fresh = s.tasks.fresh + 1 ∧
    ∀ i, i < s.tasks.fresh → u.pop.tasks.lookup i = s.tasks.lookup i := by
  obtain ⟨w,hit,frame,q,_⟩ := AsyncIteratorClose.ready_queue s main (.tick n) zero rfl
  cases Option.some.inj (hit.symm.trans ok)
  rw [idle] at q
  refine ⟨q,frame,?_,?_⟩
  · change u.tasks.queue.tail = _
    rw [q];rfl
  · obtain ⟨a,settled,rest⟩ := unpack ok
    obtain ⟨_,allocated,eq⟩ := unpack settled
    have bound := Async.State.settle_pending s.tasks.allocated zero rfl
    cases Option.some.inj (allocated.symm.trans bound)
    cases eq
    obtain ⟨_,sub,eq⟩ := unpack rest
    have found : (s.tasks.alloc.notify s.tasks.fresh [] zero).lookup s.tasks.fresh =
        some (.settled zero) := s.tasks.alloc.put_here _ _
    cases Option.some.inj (sub.symm.trans
      (Async.State.subscribe_settled found (.client s.tasks.fresh main (.step (.tick n)))))
    cases eq
    exact ⟨rfl,fun i old =>
      (Async.State.notify_preserves s.tasks.alloc _ i [] zero (Nat.ne_of_gt old)).trans
        (s.tasks.alloc_preserves i old)⟩

theorem preserved (idle : s.tasks.queue = []) (ok : spin s n = some t) :
    t.extra = s.extra ∧ t.tasks.queue = [] ∧ t.tasks.fresh = s.tasks.fresh+n ∧
      ∀ i, i < s.tasks.fresh → t.tasks.lookup i = s.tasks.lookup i := by
  induction n generalizing s with
  | zero => cases ok;exact ⟨rfl,idle,rfl,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨u,tickOk,more⟩ := unpack ok
    obtain ⟨_,same,empty,fresh,frame⟩ := one_tick idle tickOk
    obtain ⟨eq,done,size,last⟩ := ih empty more
    refine ⟨eq.trans same,done,?_,?_⟩
    · rw [size,fresh,Nat.add_right_comm,Nat.add_assoc]
    · intro i old
      exact (last i (fresh ▸ Nat.lt_succ_of_lt old)).trans (frame i old)

theorem arbitrary_count (idle : s.tasks.queue = []) (k : Nat) :
    ∃ t, spin s k = some t := by
  induction k generalizing s with
  | zero => exact ⟨_,rfl⟩
  | succ k ih =>
    obtain ⟨v,armed,_⟩ := AsyncIteratorClose.ready_queue s main (.tick k) zero rfl
    have ready : tick s k = some v := armed
    obtain ⟨t,ok⟩ := ih (one_tick idle ready).2.2.1
    exact ⟨t,repack ready ok⟩

theorem pending_all (idle : s.tasks.queue = []) (seen : gate s = some slot)
    (allocated : subject < s.tasks.fresh) (ok : spin s n = some t) :
    t.extra.state.pending = some slot ∧ t.extra.state.notified = false ∧
    t.extra.state.resumed = false ∧
    (∃ ks, t.tasks.lookup subject = some (.pending ks)) ∧
    (∃ subs, t.tasks.lookup slot = some (.pending subs)) := by
  obtain ⟨saved,noMark,noClose,small,subjectSlot,privateSlot⟩ := checkpoint seen
  obtain ⟨frame,_,_,table⟩ := preserved idle ok
  rw [frame,table subject allocated,table slot small]
  exact ⟨saved,noMark,noClose,subjectSlot,privateSlot⟩

theorem replays {p : Program} {tail : List Job}
    (idle : s.tasks.queue = []) (ok : spin s n = some t)
    (go : release t p.expected = some u) (later : Reactions.Runs p.engine u tail v) (src : Nat) :
    ∃ w js, handle p.expected s src main (.tick n) zero = some w ∧
      Reactions.Runs p.engine w (js ++ tail) v ∧ js.length = n := by
  induction n generalizing s src with
  | zero => cases ok;exact ⟨_,[],go,later,rfl⟩
  | succ n ih =>
    obtain ⟨q,armed,more⟩ := unpack ok
    obtain ⟨next,_,empty,_⟩ := one_tick idle armed
    obtain ⟨w,js,ran,rest,len⟩ := ih empty more s.tasks.fresh
    exact ⟨q,reaction s.tasks.fresh n::js,armed,.next next ran rest,
      congrArg Nat.succ len⟩
end JsProof.Test262.AsyncIteratorWait
