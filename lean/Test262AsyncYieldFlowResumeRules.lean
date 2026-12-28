import Test262AsyncYieldFlow
import Test262PromiseSpecTheorems
import Test262AsyncEdgeComplete

/-!
Explicit sequencing for immediate and deferred operands. Returning an
iterator result can suspend, finish the queued next call now, or begin
another Await that follows the first observer in the Promise queue.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 16000

namespace JsProof.Test262.AsyncYieldFlow
open Async (Outcome unitResult)

inductive Initial (p : Program) : Log → Ops → Prop
  | attach : p.clients.length = (replies p.body).length →
      Initial p {} (subscriptions 0 p.clients ++ begin (request p.clients.length) p.body)

theorem initial_iff {p s ops} : start p = some (s,ops) ↔ Initial p s ops := by
  constructor
  · intro h
    obtain ⟨_,ok,h⟩ := AsyncEdge.bind_some h
    cases h
    exact .attach (Nat.eq_of_beq_eq_true (AsyncEdge.guard_true ok))
  · rintro ⟨n⟩
    rw [start,AsyncEdge.allowed (by rw [n]; exact Nat.beq_refl _)]
    rfl

inductive Complete (f : Nat) (s : Log) (i : Nat) (v : Async.Value) : After → Log → Ops → Prop
  | suspend : s.delivered.length = i →
      Complete f s i v .hold {s with delivered := s.delivered ++ [yields v], suspended := s.suspended ++ [i]} (settled i)
  | finish : s.delivered.length = i →
      Complete f s i v .finish {s with delivered := s.delivered ++ [yields v] ++ [endReply]}
        (settled i ++ settled (i+1))
  | again : s.delivered.length = i →
      Complete f s i v .repeatYield {s with delivered := s.delivered ++ [yields v]}
        (settled i ++ immediate f undef (.yieldValue (i+1) .finish))

theorem complete_iff {f s i v a t ops} : complete f s i v a = some (t,ops) ↔ Complete f s i v a t ops := by
  constructor
  · intro h
    obtain ⟨_,ok,h⟩ := AsyncEdge.bind_some h
    have n := Nat.eq_of_beq_eq_true (AsyncEdge.guard_true ok)
    cases a <;> cases h
    · exact .suspend n
    · exact .finish n
    · exact .again n
  · intro h
    cases h with
    | suspend n | finish n | again n =>
      rw [complete,AsyncEdge.allowed (by rw [n]; exact Nat.beq_refl _)]
      rfl

inductive Resume (f : Nat) (s : Log) : Await → Async.Value → Log → Ops → Prop
  | operand {i v} :
      Resume f s (.operand i) v s (immediate f v (.yieldValue i .finish))
  | deliver {i v a t ops} : Complete f s i v a t ops →
      Resume f s (.yieldValue i a) v t ops
  | exhausted {i} : s.delivered.length = i →
      Resume f s (.emptyDelegate i) innerResult {s with delivered := s.delivered ++ [endReply]} (settled i)

theorem resume_iff {f s a v t ops} : advance f s a v = some (t,ops) ↔ Resume f s a v t ops := by
  constructor
  · intro h
    cases a with
    | operand => cases h; exact .operand
    | yieldValue => exact .deliver (complete_iff.mp h)
    | emptyDelegate =>
      rw [advance] at h
      obtain ⟨_,ok,h⟩ := AsyncEdge.bind_some h
      cases h
      obtain ⟨same,n⟩ := (Bool.and_eq_true _ _).mp (AsyncEdge.guard_true ok)
      rw [of_decide_eq_true same]
      exact .exhausted (Nat.eq_of_beq_eq_true n)
  · intro h
    cases h with
    | operand => rfl
    | deliver step => exact complete_iff.mpr step
    | exhausted n =>
      rw [advance,AsyncEdge.allowed (by
        rw [Bool.and_eq_true,n]
        exact ⟨decide_eq_true rfl,Nat.beq_refl _⟩)]
      rfl

end JsProof.Test262.AsyncYieldFlow
