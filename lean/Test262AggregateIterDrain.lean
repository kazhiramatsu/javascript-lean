import Test262AggregateIterCounter

/-!
The counter fragment has exactly n+1 calls to next, n calls to value, and n undefined entries. Induction over the number of remaining values proves this trace, preserving the entire prior heap and terminal count.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.AggregateIter
open JsProof.Values JsProof.Objects
open GlobalVisibility (ascii varKey)
open ErrorRender (text)
open ErrorCause (hidden)
open Assignment.Closing (Hooks)
open Keyed.Constructor (Reason nextKey doneKey valueKey)

def logged (start : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => (start+1) :: logged (start+1) n

def events : Nat → List Op
  | 0 => [.next]
  | n+1 => .next :: .value :: events n

def Prefix (h t : Store) := ∀ i o, h.node i = some o → t.node i = some o

theorem result_prefix (h : Store) (limit : Nat) : Prefix h (result h limit) :=
  fun _ _ ok => Heap.allocate_preserves ok (counted (h.extra.count+1) limit)

structure Drained (h t : Store) (n : Nat) : Prop where
  kept : Prefix h t
  same : t.extra.unsupported = h.extra.unsupported
  count : t.extra.count = h.extra.count+n+1
  values : t.extra.values = h.extra.values ++ logged h.extra.count n
  calls : t.extra.calls = h.extra.calls ++ events n

theorem drain (n limit : Nat) {h : Store} (iterator : h.extra.iterator = some stream.iterator)
    (count : h.extra.count + n + 1 = limit) :
    ∃ t, Spread.Visits (counterOps limit) stream h
      ⟨.exhausted,t,List.replicate n .undef⟩ ∧ Drained h t n := by
  induction n generalizing h with
  | zero =>
    have next := one_step iterator limit
    rw [ite_eq_left count] at next
    exact ⟨_,.stop next,result_prefix h limit,rfl,rfl,(List.append_nil _).symm,rfl⟩
  | succ n ih =>
    let t := send (result h limit)
    have neq : h.extra.count + 1 ≠ limit := by
      rw [← count]
      exact Nat.ne_of_lt (Nat.succ_lt_succ (Nat.lt_add_of_pos_right (Nat.succ_pos n)))
    have next := one_step iterator limit
    rw [ite_eq_right neq] at next
    have count' : t.extra.count + n + 1 = limit := by
      change h.extra.count+1+n+1 = _
      rw [Nat.add_assoc h.extra.count 1 n,Nat.add_comm 1 n]
      exact count
    obtain ⟨u,visits,done⟩ := ih (h:=t) iterator count'
    have kept : Prefix h u := fun i o ok => done.kept _ _ (result_prefix h limit i o ok)
    refine ⟨u,?_,kept,done.same,done.count.trans (count'.trans count.symm),?_,?_⟩
    · rw [List.replicate_succ]
      exact .item (rest:=⟨.exhausted,u,List.replicate n .undef⟩) next visits
    · rw [done.values,logged]
      exact List.append_assoc h.extra.values [h.extra.count+1] _
    · rw [done.calls,events]
      exact (List.append_assoc (h.extra.calls ++ [.next]) [.value] _).trans
        (List.append_assoc h.extra.calls [.next] _)

theorem expanded (n : Nat) :
    ∃ t, Spread.Expands (counterOps (n+1)) (counter (n+1))
      ⟨.exhausted,t,List.replicate n .undef⟩ ∧ Drained (active (n+1)) t n := by
  have begin := acquire (n+1)
  obtain ⟨t,visit,ok⟩ := drain n (n+1) begin.2.1 (by rw [begin.2.2.1,Nat.zero_add])
  exact ⟨_,.ready begin.1 visit,ok⟩

end JsProof.Test262.AggregateIter
