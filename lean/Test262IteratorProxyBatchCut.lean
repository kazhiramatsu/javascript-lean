import Test262IteratorProxyBatchLoop

/-! Checkpoint an active helper after its first unchecked request. This
keeps proxy creation, the first update and subsequent calls separately
checkable without weakening the equality on the heap or pending list. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProxyBatch
open Objects
open IteratorTrace (Memory Cell)
open IteratorTrap (Graph)
open Assignment.Closing (Hooks)

def advance (ops : Hooks Cell) (id : ObjectId) : Nat → Memory → Option (Nat × Memory)
  | 0,h => some (0,h)
  | k+1,h => do
    let (.normal _,t) ← IteratorConsumer.resume ops h id .next [] | none
    return (k,t)

theorem after_first {ops id n h k t} (made : advance ops id n h = some (k,t)) :
    requests ops id n h = requests ops id k t := by
  cases n with
  | zero => cases made; rfl
  | succ n =>
    rw [advance] at made
    obtain ⟨_,ran,rest⟩ := Assign.bind_some_iff.mp made
    split at rest
    next eq =>
      cases eq
      cases rest
      rw [requests,ran]
      rfl
    · cases rest

abbrev Mid := Option (Graph × ObjectId × Nat) × State

def pause (p : Program) : State → Option Mid
  | (cls,[],h) => some (none,cls,[],h)
  | (cls,q :: ps,h) => do
    let (g,i,u) ← setup p cls q h
    let (k,t) ← advance (hooks g p.limit q.item.action) i p.requests u
    return (some (g,i,k),cls,q::ps,t)

def finish (p : Program) : Mid → Option State
  | (none,cls,[],h) => some (cls,[],h)
  | (some (g,i,k),cls,q :: ps,t) => do
    let v ← requests (hooks g p.limit q.item.action) i k t
    guard (decide (IteratorProxyField.joined v g.relay.log p.separator = some (expected p q)))
    return (cls,ps,v)
  | _ => none

theorem step_cut {p s u v} (first : pause p s = some u) (last : finish p u = some v) :
    step p s = some v := by
  obtain ⟨cls,ps,h⟩ := s
  cases ps with
  | nil => cases first; exact last
  | cons q ps =>
    rw [pause] at first
    obtain ⟨⟨g,i,t⟩,made,rest⟩ := Assign.bind_some_iff.mp first
    obtain ⟨⟨k,w⟩,ran,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    rw [finish] at last
    obtain ⟨z,calls,rest⟩ := Assign.bind_some_iff.mp last
    obtain ⟨_,log,done⟩ := Assign.bind_some_iff.mp rest
    cases done
    have trialDone : trial p cls q h = some z := by
      unfold trial
      refine Assign.bind_some_iff.mpr ⟨_,made,?_⟩
      refine Assign.bind_some_iff.mpr ⟨z,?_,?_⟩
      · rw [after_first ran]; exact calls
      · exact Assign.bind_some_iff.mpr ⟨_,log,rfl⟩
    rw [step,trialDone]
    rfl

end JsProof.Test262.IteratorProxyBatch
