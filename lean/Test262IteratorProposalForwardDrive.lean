import Test262IteratorProposalForwardPull

/-! Explicit next calls repeat the property lookup. A for-of loop
captures next once and advances until the successful done step. -/
set_option backward.match.sparseCases false
namespace JsProof.Test262.IteratorProposalForward
open Objects
open IteratorTrace (Memory)
open IteratorProposalClosing (Frame)
open IteratorProposalStream (Hooks Advanced advance advanced)

def requests (ops : Hooks) : Nat → Frame → Memory → Option Memory
  | 0,_,h => some h
  | n+1,f,h => do
    let (_,g,t) ← IteratorProposalStream.advance ops f h
    requests ops n g t

inductive Requests (ops : Hooks) : Nat → Frame → Memory → Memory → Prop where
  | endAt : Requests ops 0 f h h
  | next (step : Advanced ops f h i g t) (rest : Requests ops n g t u) :
      Requests ops (n+1) f h u

theorem requested {ops n f h z} (ok : requests ops n f h = some z) : Requests ops n f h z := by
  induction n generalizing h f with
  | zero => cases ok; exact .endAt
  | succ _ ih =>
    rw [requests] at ok
    obtain ⟨⟨_,g,t⟩,first,ok⟩ := Assign.bind_some_iff.mp ok
    exact .next (advanced first) (ih ok)

def exhaust (ops : Hooks) : Nat → Frame → Memory → Option Memory
  | 0,_,_ => none
  | n+1,f,h => do
    let (v,g,t) ← tick ops f h
    match v with
    | none => return t
    | some _ => exhaust ops n g t

inductive Exhausted (ops : Hooks) : Frame → Memory → Memory → Prop where
  | endAt (step : Tick ops f h none g t) : Exhausted ops f h t
  | next (step : Tick ops f h (some v) g t) (rest : Exhausted ops g t u) : Exhausted ops f h u

theorem exhausted {ops n f h z} (ok : exhaust ops n f h = some z) : Exhausted ops f h z := by
  induction n generalizing h f with
  | zero => cases ok
  | succ _ ih =>
    rw [exhaust] at ok
    obtain ⟨⟨v,g,t⟩,first,ok⟩ := Assign.bind_some_iff.mp ok
    cases v with
    | none => cases ok; exact .endAt (stepped first)
    | some => exact .next (stepped first) (ih ok)

end JsProof.Test262.IteratorProposalForward
