import JSourceIndexCast

/-! An exhaustive partition of all UTF-16 property names, including
non-canonical and arbitrarily large spellings. The inner option is a
descriptor, so a missing field is distinct from an excluded signed key.
The ordinary own-property table is empty on the newly allocated box. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total Restore

open Values
open JsProof.Test262.StringExotic
open JsProof.Test262.BoxedBrand (Receiver Family freshId State World)


theorem NumberInput.unchanged (name : Text) :
    StringReplay.different name = false ↔
      ∃ x, x ≤ 2147483648 ∧ name = ByteIndex.digits x := by
  constructor
  · intro same
    have eq : (units name == StringReplay.printed name) = true := by
      rw [StringReplay.different,StringReplay.adjusted_eq,Bool.not_eq_false'] at same
      exact same
    rw [T.beq_iff,NumberInput.reprint] at eq
    exact ⟨(StringReplay.signed name).natAbs,NumberInput.absolute _,
      Datum.text.inj (Value.primitive.inj (T.val.inj eq))⟩
  · rintro ⟨x,bound,rfl⟩
    exact Bool.eq_false_iff.mpr (fun h => (Nat.not_lt_of_ge bound)
      ((NumberInput.roundtrip _).mp h))

theorem NumberInput.any_hazard (name : Text) :
    (StringReplay.different name = false ∧ StringReplay.signed name < 0) ↔
      name = decimalUnits := by
  constructor
  · intro h
    obtain ⟨x,_,rfl⟩ := (NumberInput.unchanged name).mp h.1
    rw [(NumberInput.hazard x).mp h]
    rfl
  · rintro rfl
    exact (NumberInput.hazard _).mpr (rfl : 2147483648 = 2147483648)

def IndexReport.answer (s name : Text) : Option (Option Descriptor) :=
  if StringReplay.different name then some none
  else if StringReplay.signed name < 0 then none
  else some (StringIndex.property s (.string name))

theorem IndexReport.excluded (s name : Text) :
    IndexReport.answer s name = none ↔ name = decimalUnits := by
  rw [← NumberInput.any_hazard,IndexReport.answer]
  by_cases different : StringReplay.different name = true
  · simp [different]
  rw [ite_eq_right different,and_iff_right (Bool.eq_false_iff.mpr different)]
  split
  next neg => exact iff_of_true rfl neg
  next pos => exact iff_of_false (by simp) pos

theorem IndexReport.within {x : Nat} (s : Text) (small : x < 2147483648) :
    IndexReport.answer s (ByteIndex.digits x) =
      some (StringIndex.property s (Assign.indexKey x)) := by
  have signed := (NumberInput.arithmetic x).mpr small
  have same : StringReplay.signed (ByteIndex.digits x) = x := signed.1
  rw [IndexReport.answer, ite_eq_right (fun h => (by omega : ¬ 2147483648 < x)
    ((NumberInput.roundtrip _).mp h)),same,ite_eq_right (by omega)]
  rfl

theorem IndexReport.beyond {x : Nat} (s : Text) (large : 2147483648 < x) :
    IndexReport.answer s (ByteIndex.digits x) = some none := by
  rw [IndexReport.answer,ite_eq_left ((NumberInput.roundtrip _).mpr large)]

theorem IndexReport.lookup {s name : Text} {d : Option Descriptor}
    (valid : Text.Valid s) (spelling : Text.Valid name)
    (issued : IndexReport.answer s name = some d) :
    StringReplay.Lookup s name d := by
  by_cases change : StringReplay.different name = true
  · rw [IndexReport.answer,ite_eq_left change] at issued
    exact (Option.some.inj issued) ▸ StringReplay.absence valid spelling change
  obtain ⟨x,le,rfl⟩ := (NumberInput.unchanged name).mp (Bool.eq_false_iff.mpr change)
  have small : x < 2147483648 := by
    apply Nat.lt_of_le_of_ne le
    intro eq
    have blocked := (IndexReport.excluded s (ByteIndex.digits x)).mpr (by rw [eq];rfl)
    rw [blocked] at issued
    contradiction
  rw [IndexReport.within s small] at issued
  have modern := ByteIndex.replay valid small (Option.some.inj issued)
  refine ⟨valid,ByteIndex.allocated s valid,fun cfg cx => ?_⟩
  have h := modern.allocated_lookup ((NumberInput.arithmetic x).mpr small) cfg cx
  obtain ⟨key,out,proof⟩ := h.2
  exact ⟨ByteIndex.spelling x,out,key,proof⟩

/-- Apart from the single signed boundary, disagreement is possible
only on a present character strictly beyond that boundary. -/
theorem IndexReport.agreement (s name : Text) (bound : s.length ≤ Arrays.maxLength) :
    IndexReport.answer s name = some (StringIndex.property s (.string name)) ↔
    name ≠ decimalUnits ∧ ∀ i, i < s.length → name = ByteIndex.digits i → i < 2147483648 := by
  constructor
  · intro h
    have safe : name ≠ decimalUnits := by
      intro eq
      rw [(IndexReport.excluded s _).mpr eq] at h
      contradiction
    refine ⟨safe,?_⟩
    rintro i hit rfl
    by_cases small : i < 2147483648
    · exact small
    have ne : i ≠ 2147483648 := fun h => safe (by rw [h];rfl)
    rw [IndexReport.beyond s (show 2147483648 < i by omega)] at h
    exact False.elim (((StringIndex.absent bound).mp (Option.some.inj h.symm)) i hit rfl)
  · rintro ⟨safe,all⟩
    by_cases changed : StringReplay.different name = true
    · have miss : StringIndex.property s (.string name) = none := by
        apply (StringIndex.absent bound).mpr
        intro i hit same
        have key : name = ByteIndex.digits i := Key.string.inj same
        have small := all i hit key
        rw [key] at changed
        exact (Nat.not_lt_of_ge (Nat.le_of_lt small)) ((NumberInput.roundtrip i).mp changed)
      rw [IndexReport.answer,ite_eq_left changed,miss]
    have nonneg : ¬ StringReplay.signed name < 0 := fun neg =>
      safe ((NumberInput.any_hazard _).mp ⟨Bool.eq_false_iff.mpr changed,neg⟩)
    rw [IndexReport.answer,ite_eq_right changed,ite_eq_right nonneg]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.NumberInput.unchanged
#print axioms JsProof.JSCert.Source.NumberInput.any_hazard
#print axioms JsProof.JSCert.Source.IndexReport.excluded
#print axioms JsProof.JSCert.Source.IndexReport.within
#print axioms JsProof.JSCert.Source.IndexReport.beyond
#print axioms JsProof.JSCert.Source.IndexReport.lookup
#print axioms JsProof.JSCert.Source.IndexReport.agreement
