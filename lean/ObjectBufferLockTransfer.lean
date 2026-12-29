import ObjectBufferProtection
import ObjectBufferMoveViews

/-!
TC39 Immutable ArrayBuffers (2026-11-13), §25.1.3.3–5.
The length conversion is a state transition. A post-conversion detached
check uses the returned buffer. Only ordinary undefined detach keys are modeled.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Objects.Buffers.Lock
open JsProof.Values

inductive Policy where
  | preserve | fixed | immutable
  deriving Repr, DecidableEq, Lean.ToExpr

def Policy.operation : Policy → Move.Method
  | .preserve => .transfer
  | .fixed | .immutable => .fixed

inductive Fault where
  | slot | shared | detached | immutable | range | raised (v : Value)
  deriving Repr, DecidableEq, Lean.ToExpr

/-- Detachment does not require an attached buffer. Entries without the
slot and shared buffers are outside this operation. -/
def detach (b : Buffer) : Option Buffer :=
  if b.slots.isShared || b.immutable then none else some ⟨.detached b.slots.limit,false⟩

theorem detach_iff :
    detach b = some t ↔ b.slots.isShared = false ∧ b.immutable = false ∧
      t = ⟨.detached b.slots.limit,false⟩ := by
  rw [detach]
  cases b.slots.isShared <;> cases b.immutable <;>
    simp only [Bool.false_or,Bool.true_or,Bool.false_eq_true,Bool.true_eq_false,
      ite_false,ite_true,false_and,true_and,Option.some.injEq]
  · exact eq_comm
  all_goals exact ⟨fun no => (by cases no),False.elim⟩

theorem detached_again (ok : detach b = some t) : detach t = some t := by
  rw [(detach_iff.mp ok).2.2]
  rfl

structure Answer where
  source : Buffer
  result : Except Fault Buffer

def returned (policy : Policy) (r : Move.Result) : Answer :=
  ⟨⟨r.source,false⟩,.ok ⟨r.dest,policy == .immutable⟩⟩

/-- Already-converted newLength. No result is claimed when a resource
or size precondition of the successful allocation has not been established. -/
def commit (policy : Policy) (b : Buffer) (n : Nat) : Option Answer :=
  match b.slots with
  | .shared .. => none
  | .detached _ => some ⟨b,.error .detached⟩
  | .array .. =>
    if b.immutable then some ⟨b,.error .immutable⟩
    else (Move.perform policy.operation (some n) b.slots).map (returned policy)

inductive Committed (policy : Policy) (n : Nat) : Buffer → Answer → Prop where
  | detached : Committed policy n ⟨.detached cap,flag⟩
      ⟨⟨.detached cap,flag⟩,.error .detached⟩
  | immutable : Committed policy n ⟨.array old cap,true⟩
      ⟨⟨.array old cap,true⟩,.error .immutable⟩
  | moved : Move.Performed policy.operation (some n) (.array old cap) result →
      Committed policy n ⟨.array old cap,false⟩ (returned policy result)

theorem commit_iff : commit policy b n = some a ↔ Committed policy n b a := by
  constructor
  · intro ok
    obtain ⟨slot,flag⟩ := b
    cases slot with
    | shared => cases ok
    | detached => cases ok; exact .detached
    | array old cap =>
      cases flag with
      | true => cases ok; exact .immutable
      | false =>
        change (Move.perform _ _ _).map _ = _ at ok
        cases made : Move.perform policy.operation (some n) (.array old cap) with
        | none => rw [made] at ok; cases ok
        | some result =>
          rw [made] at ok
          cases ok
          exact .moved (Move.performed_iff.mp made)
  · intro ok
    cases ok with
    | detached | immutable => rfl
    | moved done =>
      change (Move.perform _ _ _).map _ = _
      rw [Move.performed_iff.mpr done]
      rfl

theorem Committed.frozen {n b t dst}
    (ok : Committed .immutable n b ⟨t,.ok dst⟩) :
    detach b = some t ∧ dst = ⟨.array n none,true⟩ ∧ dst.valid := by
  cases ok with
  | moved done =>
    cases done with
    | copy allocated =>
      have size := created allocated
      change Slots.create false n none = _ at allocated
      rw [Slots.create] at allocated
      split at allocated
      · cases allocated
        exact ⟨rfl,rfl,size.1,fun _ => ⟨_,rfl⟩⟩
      · cases allocated

theorem Committed.bytes {n b t dst}
    (ok : Committed .immutable n b ⟨t,.ok dst⟩)
    {source target : Nat} (different : source ≠ target) (h : DataViews.Bytes) :
    Move.Copy source target b.slots.size dst.slots.size h
      (Move.copied source target b.slots.size n h) := by
  rw [ok.frozen.2.1]
  exact Move.copy_bytes different _ _ _

end JsProof.Objects.Buffers.Lock
