import JRestoreString
import JGuardFacts
import ObjectStringExotic

/-!
Given an already resolved key in the common signed-32 window, the
repaired guard supplies the correct length and prevents negative starts.
We relate the selected unit to ObjectStringExotic (ECMA-262 §10.4.3.5).
There is no claim about resolving a source expression to that key.
-/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure

open Objects Typed.Execution

theorem windowIff (s i len : T) :
    Guard.stringWindow s i len = true ↔
      ∃ (u : List Nat) (k : Nat), s = units u ∧ i = .z k ∧
        len = .z u.length ∧ k < 2147483648 := by
  constructor
  · intro h
    unfold Guard.stringWindow at h
    split at h
    · rename_i u k n
      obtain ⟨lo,hi,rfl⟩ := of_decide_eq_true h
      exact ⟨u,k.toNat,rfl,congrArg T.z (Int.toNat_of_nonneg lo).symm,rfl,by omega⟩
    · contradiction
  · rintro ⟨u,k,rfl,rfl,rfl,hi⟩
    apply decide_eq_true
    exact ⟨by omega,by omega,rfl⟩

theorem windowSub {s i len : T} (ok : Guard.stringWindow s i len = true) (cfg : Input) :
    ∃ (u : List Nat) (k : Nat), s = units u ∧ i = .z k ∧ len = .z u.length ∧
      op cfg "string_sub" [s,i,.z 1] = units (sourceSub u k 1) := by
  obtain ⟨u,k,rfl,rfl,rfl,_⟩ := (windowIff _ _ _).mp ok
  exact ⟨u,k,rfl,rfl,rfl,sourceSubstring cfg u (by omega) (by decide)⟩

theorem unitSlice (s : List Nat) (i : Nat) (h : i < s.length) :
    (s.drop i).take 1 = [s[i]] := by
  induction s generalizing i with
  | nil => contradiction
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ h)

theorem rawUnit (cfg : Input) (s : List Nat) (i : Nat) (h : i < s.length) :
    op cfg "string_sub" [units s,.z i,.z 1] = units [s[i]] := by
  rw [rawSubstring]
  exact congrArg units (unitSlice s i h)

/-- The key bound alone suffices for the explicit lookup. -/
theorem indexUnit (u : List Nat) {k : Nat} (small : k < Arrays.maxLength)
    (within : k < u.length) :
    StringIndex.property u (Assign.indexKey k) = some (StringIndex.data u[k]) := by
  rw [StringIndex.property,StringIndex.index_of small]
  change (Values.Text.unitAt u k >>= fun n => some (StringIndex.data n)) = _
  rw [Values.Text.unitAt_get within]
  rfl

theorem indexAbsent (u : List Nat) {k : Nat} (small : k < Arrays.maxLength)
    (beyond : u.length ≤ k) :
    StringIndex.property u (Assign.indexKey k) = none := by
  rw [StringIndex.property,StringIndex.index_of small]
  change (Values.Text.unitAt u k >>= fun n => some (StringIndex.data n)) = _
  rw [Values.Text.unitAt,dite_eq_right (Nat.not_lt.mpr beyond)]
  rfl

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.windowIff
#print axioms JsProof.JSCert.Restore.windowSub
#print axioms JsProof.JSCert.Restore.unitSlice
#print axioms JsProof.JSCert.Restore.rawUnit
#print axioms JsProof.JSCert.Restore.indexUnit
#print axioms JsProof.JSCert.Restore.indexAbsent
