import JExecutionEraseFacts

/-! The exact residual case for Uint32 comparisons. The old test compares
the representation of two Number values. The execution test compares
them numerically, including the two signed zeros. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Erasure.Repaired
open Concrete Typed Values


theorem liftInt (n : Int) : op {} "JsNumber.of_int" [.z n] = num (.ofInt n) := by
  have ok : (T.z n).ok = true := by simp [T.ok]
  simp only [op,ok,List.all_cons,List.all_nil]
  rfl

theorem compared {i x : T} {b : Bool} (h : Execution.Guard.lengthMatch i x = some b) :
    ∃ n y, i = .z n ∧ x = num y ∧ 0 ≤ n ∧ n ≤ 4294967295 ∧
      (Number.ofInt n).strictEqual y = b := by
  cases i with
  | z n =>
    cases x with
    | val v =>
      cases v with
      | primitive p =>
        cases p with
        | number y =>
          simp only [Execution.Guard.lengthMatch] at h
          split at h
          · rename_i range
            exact ⟨n,y,rfl,rfl,range.1,range.2,Option.some.inj h⟩
          · contradiction
        | _ => contradiction
      | _ => contradiction
    | _ => contradiction
  | _ => contradiction

theorem unequalLength {i : E .t_int} {x : E .t_number}
    (h : Execution.Guard.lengthMatch i.val x.val = some false) : F.JsNumber_of_int_1 i ≠ x := by
  obtain ⟨n,y,hi,hx,_,_,neq⟩ := compared h
  apply erase_ne.mpr
  change op {} "JsNumber.of_int" [i.val] ≠ x.val
  rw [hi,hx,liftInt]
  intro same
  have eq : Number.ofInt n = y := by
    unfold num at same
    injection same with same
    injection same with same
    exact Datum.number.inj same
  rw [← eq] at neq
  exact Bool.false_ne_true (neq.symm.trans ((Number.strictEqual_self _).mpr (Number.int_not_nan n)))

theorem compared_zero {i : E .t_int} {x : E .t_number}
    (h : Execution.Guard.lengthMatch i.val x.val = some true) :
    F.JsNumber_of_int_1 i = x ∨ (i.val = .z 0 ∧ x.val = num .negZero) := by
  obtain ⟨n,y,hi,hx,_,_,eq⟩ := compared h
  rw [erase_eq]
  change op {} "JsNumber.of_int" [i.val] = x.val ∨ _
  rw [hi,hx,liftInt]
  rcases ((Number.strictEqual_iff _ _).mp eq).2.2 with same | ⟨z,a⟩ | ⟨z,_⟩
  · exact .inl (congrArg num same)
  · have n0 : n = 0 := (Number.int_zero_iff n).mp (by rw [z]; rfl)
    exact .inr ⟨congrArg T.z n0,congrArg num a⟩
  · have n0 : n = 0 := (Number.int_zero_iff n).mp (by rw [z]; rfl)
    rw [n0] at z
    contradiction

theorem mismatch_iff {i : E .t_int} {x : E .t_number} :
    Execution.Guard.lengthMatch i.val x.val = some true ∧ F.JsNumber_of_int_1 i ≠ x ↔
    i.val = .z 0 ∧ x.val = num .negZero := by
  constructor
  · rintro ⟨h,ne⟩
    exact (compared_zero h).resolve_left ne
  · rintro ⟨hi,hx⟩
    refine ⟨?_,erase_ne.mpr ?_⟩
    · rw [hi,hx]
      rfl
    · change op {} "JsNumber.of_int" [i.val] ≠ x.val
      rw [hi,hx,liftInt]
      exact nofun

theorem actual_mismatch :
    let i : E .t_int := ⟨.z 0,.integer 0⟩
    let x : E .t_number := ⟨num .negZero,.number _⟩
    Execution.Guard.lengthMatch i.val x.val = some true ∧ F.JsNumber_of_int_1 i ≠ x :=
  mismatch_iff.mpr ⟨rfl,rfl⟩

end JsProof.JSCert.Erasure.Repaired

#print axioms JsProof.JSCert.Erasure.Repaired.liftInt
#print axioms JsProof.JSCert.Erasure.Repaired.compared
#print axioms JsProof.JSCert.Erasure.Repaired.unequalLength
#print axioms JsProof.JSCert.Erasure.Repaired.compared_zero
#print axioms JsProof.JSCert.Erasure.Repaired.mismatch_iff
#print axioms JsProof.JSCert.Erasure.Repaired.actual_mismatch
