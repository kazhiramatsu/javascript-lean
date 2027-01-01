import JSourceTruth

/-! Equality compares the represented numbers rather than an untrusted
host equality. The same-type helper only promises agreement when both
input tags actually describe the corresponding operands. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Values Typed
variable {N : Type} [DecidableEq N] {ext : External N} {rep : Encoding N}

theorem strictNumber (e : Constants ext rep) (x y : N) :
    (rep.number x).strictEqual (rep.number y) =
      equality_test_for_same_type ext .type_number
        (.value_prim (.prim_number x)) (.value_prim (.prim_number y)) := by
  apply Bool.eq_iff_iff.mpr
  rw [Number.strictEqual_iff]
  simp only [ne_eq,e.notNumber,e.pos,e.neg,number_eq,equality_test_for_same_type]
  split
  · simp_all
  split
  · simp_all
  split
  · next h => exact ⟨fun _ => rfl, fun _ => ⟨by assumption,by assumption,.inr (.inl h)⟩⟩
  · split
    · next h => exact ⟨fun _ => rfl, fun _ => ⟨by assumption,by assumption,.inr (.inr h)⟩⟩
    · simp_all
      grind

theorem sameValueIff (e : Constants ext rep) (x y : Val N) :
    same_value ext x y ↔ x = y := by
  have ne := e.different
  rcases x with (_ | _ | x | x | x) | x <;> rcases y with (_ | _ | y | y | y) | y
  all_goals simp [same_value,type_of,type_of_prim]
  grind

theorem sameValue (e : Constants ext rep) (x y : Val N) :
    (rawVal rep x == rawVal rep y) = true ↔ same_value ext x y := by
  rw [rawSame,sameValueIff e]

theorem strictKernel (e : Constants ext rep) (x y : Val N) :
    strictEq (rawVal rep x) (rawVal rep y) = strict_equality_test ext x y := by
  have textEq (a b : Bytes) : widen a = widen b ↔ a = b :=
    ⟨widenInjective,congrArg _⟩
  have locEq (a b : Location) : address a = address b ↔ a = b :=
    ⟨addressInjective,congrArg _⟩
  rcases x with (_ | _ | x | x | x) | x <;> rcases y with (_ | _ | y | y | y) | y
  all_goals first
    | exact strictNumber e _ _
    | apply Bool.eq_iff_iff.mpr
      simp [strict_equality_test,equality_test_for_same_type,type_of,type_of_prim,
        rawVal,rawPrim,datum,strictEq,T.beq_iff,loc,textEq,locEq]

theorem strictValue (e : Constants ext rep) (x y : Val N) :
    (F.strict_equality_test_2 (asVal rep x) (asVal rep y)).val =
      flag (strict_equality_test ext x y) := by
  change op {} "strict_equality_test" [rawVal rep x,rawVal rep y] = _
  rw [← strictKernel e]
  simp only [op,rawClean,List.all_cons,List.all_nil]
  rfl

theorem tagSafe (ty : Tag) : (asTag ty).val.ok = true := by
  cases ty <;> apply (show ∀ k, (atom k).ok = true from by simp [atom,T.ok]) _

theorem tagAgreement (e : Constants ext rep) (ty : Tag) (x y : Val N)
    (tx : type_of x = ty) (ty' : type_of y = ty) :
    (F.equality_test_for_same_type_3 (asTag ty) (asVal rep x) (asVal rep y)).val =
      flag (equality_test_for_same_type ext ty x y) := by
  have h := strictKernel e x y
  simp only [strict_equality_test,tx,ty',ite_true] at h
  change op {} "equality_test_for_same_type" [(asTag ty).val,rawVal rep x,rawVal rep y] = _
  rw [← h]
  simp only [op,tagSafe,rawClean,List.all_cons,List.all_nil]
  rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.strictNumber
#print axioms JsProof.JSCert.Source.sameValueIff
#print axioms JsProof.JSCert.Source.sameValue
#print axioms JsProof.JSCert.Source.strictKernel
#print axioms JsProof.JSCert.Source.strictValue
#print axioms JsProof.JSCert.Source.tagSafe
#print axioms JsProof.JSCert.Source.tagAgreement
