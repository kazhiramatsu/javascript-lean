import Test262BufferWindowHook

/-!
A complete byte comparison is stable under writes, resizes and detachment of the disjoint source. It is independent of byte order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.BufferWindow
open JsProof.Values JsProof.Objects JsProof.Objects.Buffers
open JsProof.Objects.Buffers.Lock
open JsProof.Objects.Buffers.Move
open JsProof.Objects.DataViews
open JsProof.Objects.Buffers.Lock.Window

def test (h : Bytes) (i n : Nat) : Bool :=
  match peek 2 h true i with
  | .primitive d => Harness.same d (.number (.ofNat n))
  | _ => false

theorem test_iff (h : Bytes) (i n : Nat) :
    test h i n = true ↔ ∀ le, peek 2 h le i = sizeValue n := by
  constructor
  · intro yes le
    have same : peek 2 h le i = peek 2 h true i := by
      rw [peek,peek,lane_read,lane_read]
    rw [same]
    rw [test] at yes
    split at yes
    next _ eq =>
      rw [eq]
      exact congrArg Objects.Value.primitive ((Harness.same_iff _ _).mp yes)
    · cases yes
  · intro expected
    rw [test,expected true]
    exact (Harness.same_iff _ _).mpr rfl

def matchesBytes (h : Bytes) : Nat → List Nat → Bool
  | _, [] => true
  | i, x::xs => test h i x && matchesBytes h (i+1) xs

inductive Viewed (h : Bytes) : Nat → List Nat → Prop where
  | end_ : Viewed h i []
  | byte : (∀ le, peek 2 h le i = sizeValue n) →
    Viewed h (i+1) ns → Viewed h i (n::ns)

theorem viewed_iff : matchesBytes h i ns = true ↔ Viewed h i ns := by
  induction ns generalizing i with
  | nil => exact ⟨fun _ => .end_,fun _ => rfl⟩
  | cons n ns ih =>
    rw [matchesBytes,Bool.and_eq_true,test_iff,ih]
    exact ⟨fun a => .byte a.1 a.2,fun v => by cases v with | byte a b => exact ⟨a,b⟩⟩

theorem Viewed.index {h i ns j n} (v : Viewed h i ns) (seen : entry ns j = some n)
    (le : Bool) : peek 2 h le (i+j) = sizeValue n := by
  induction v generalizing j with
  | end_ => cases seen
  | byte a _ ih =>
    cases j with
    | zero => cases seen; exact a le
    | succ j =>
      rw [Nat.add_succ,← Nat.succ_add]
      exact ih (j := j) seen

def Preserves (h t : Bytes) := ∀ i, t 2 i = h 2 i

theorem Viewed.stable (ok : Viewed h i ns) (same : Preserves h t) : Viewed t i ns := by
  induction ok with
  | end_ => exact .end_
  | byte a _ ih =>
    refine .byte (fun le => ?_) ih
    rw [← a le,peek,peek,lane_read,lane_read,same]

theorem write_preserves {x n h t} (ok : write 0 x n h = some t) : Preserves h t := by
  obtain ⟨_,_,store⟩ := write_stores ok true
  exact fun i => store.outside _ i (.inl (by decide : 2 ≠ 0))

theorem resize_preserves {n old m s t u}
    (ok : resize n (Lock.receiver old (some m)) s = some (t,u)) : Preserves s.data u.data := by
  obtain ⟨_,_,_,step,_,rfl⟩ := resized ok
  exact fun i => step.frame (by decide : 2 ≠ 0) i

theorem same_after_changes {i ns h t u old m n value k} {log : List Mark}
    (initial : Viewed h i ns) (writeOk : write 0 0 value h = some t)
    (resizeOk : resize n (Lock.receiver old (some m)) ⟨t,log⟩ = some (u,k)) :
    Viewed t i ns ∧ Viewed k.data i ns ∧
      ∀ b w, action .detach u k = some (b,w) → Viewed w.data i ns := by
  have after := initial.stable (write_preserves writeOk)
  have later := after.stable (resize_preserves resizeOk)
  refine ⟨after,later,?_⟩
  intro b w done
  unfold action at done
  obtain ⟨_,_,eq⟩ := GeneratorMeta.unpack done
  cases eq
  exact later

end JsProof.Test262.BufferWindow
