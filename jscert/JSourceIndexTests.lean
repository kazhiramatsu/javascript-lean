import JSourceIndexHeap

/-! Concrete checks at both signed bounds and over UTF-16. The large
witnesses instantiate universal theorems, without allocating giant heaps. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false
set_option exponentiation.threshold 4096

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)


theorem IndexReport.zero :
    (Subscript.literal (.number .negZero)).key = some (ByteIndex.digits 0) ∧
    (Subscript.literal (.text [45,48])).key = some [45,48] ∧
    IndexReport.answer [97] (ByteIndex.digits 0) = some (some (StringIndex.data 97)) ∧
    IndexReport.answer [97] [45,48] = some none := by
  refine ⟨by decide +kernel,rfl,?_,?_⟩
  · rw [IndexReport.within _ (by decide)]
    rfl
  · rw [IndexReport.answer,ite_eq_left (NumberInput.nonindex (by decide +kernel))]

theorem IndexReport.lexical :
    ∀ name ∈ [[48,48],[49,46,48],[43,49],[48,120,49],[49,95,48],[32,49]],
      StringReplay.different name = true := by
  intro name mem
  exact NumberInput.nonindex ((show ∀ n ∈ [[48,48],[49,46,48],[43,49],[48,120,49],
    [49,95,48],[32,49]], StringIndex.index (.string n) = none by decide +kernel) _ mem)

theorem IndexReport.surrogate :
    ByteIndex.Matched (IndexReport.fill 1 55296) 0 (.text [55296])
      (some (StringIndex.data 55296)) := by
  exact IndexReport.common (p := IndexReport.fill 1 55296) (i := 0)
    (created (by decide)) (by decide) (by intro _ _ impossible; contradiction)

theorem IndexReport.top :
    StringReplay.Lookup [97] (ByteIndex.digits 2147483647) none := by
  refine IndexReport.lookup (by intro n inside; simp at inside; omega)
    (NumberInput.valid _) ?_
  rw [IndexReport.within _ (by decide),indexAbsent _ (by decide) (by decide)]

theorem IndexReport.first_excluded (s : Text) :
    IndexReport.answer s (ByteIndex.digits 2147483648) = none :=
  (IndexReport.excluded _ _).mpr rfl

theorem IndexReport.first_mismatch :
    IndexReport.Missed (IndexReport.fill 2147483650 97) 2147483649 97 :=
  (IndexReport.first (i := 2147483649) (u := 97) (by decide) (by decide) (by decide)).1

theorem IndexReport.last_mismatch :
    IndexReport.Missed (IndexReport.fill 4294967295 65) 4294967294 65 :=
  (IndexReport.first (i := 4294967294) (u := 65) (by decide) (by decide) (by decide)).1

theorem IndexReport.unreachable (s : Text) (size : s.length ≤ Arrays.maxLength) :
    IndexReport.answer s (ByteIndex.digits 4294967295) = some none ∧
    StringIndex.property s (Assign.indexKey 4294967295) = none := by
  refine ⟨IndexReport.beyond _ (by decide),?_⟩
  apply (StringIndex.absent size).mpr
  intro i hit eq
  have same := NumberInput.injective.mp
    (show units (ByteIndex.digits 4294967295) = units (ByteIndex.digits i)
      from congrArg units (Key.string.inj eq))
  exact (Nat.ne_of_lt (Nat.lt_of_lt_of_le hit size)) same.symm
end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.IndexReport.zero
#print axioms JsProof.JSCert.Source.IndexReport.lexical
#print axioms JsProof.JSCert.Source.IndexReport.surrogate
#print axioms JsProof.JSCert.Source.IndexReport.top
#print axioms JsProof.JSCert.Source.IndexReport.first_excluded
#print axioms JsProof.JSCert.Source.IndexReport.first_mismatch
#print axioms JsProof.JSCert.Source.IndexReport.last_mismatch
#print axioms JsProof.JSCert.Source.IndexReport.unreachable
