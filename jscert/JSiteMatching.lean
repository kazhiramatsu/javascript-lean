import JSiteRejected
import JSiteAbort
import JGuardFacts

/-!
Evidence for successful tests. A disjunction keeps its original
alternatives. A successful match in one alternative supplies no
information about unused variables in another alternative.
-/
namespace JsProof.JSCert.Typed.Matching
open Concrete Total

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000
set_option backward.match.sparseCases false
set_option Elab.async false

theorem toAccessor (x : E .t_attributes_data) (ok : x.val.ok = true) :
    Safe (F.attributes_accessor_of_attributes_data_1 x) := by
  obtain ⟨v,w,b,c,eq⟩ := Stored.typed x.property ok
  exact total_attributes_accessor_of_attributes_data_1 _ ok v w b c eq

theorem toData (x : E .t_attributes_accessor) (ok : x.val.ok = true) :
    Safe (F.attributes_data_of_attributes_accessor_1 x) := by
  obtain ⟨g,s,b,c,eq⟩ := Stored.typed x.property ok
  exact total_attributes_data_of_attributes_accessor_1 _ ok g s b c eq

theorem readWritable (x : E .t_attributes_data) (ok : x.val.ok = true) :
    Safe (F.attributes_data_writable_1 x) := by
  obtain ⟨v,w,b,c,eq⟩ := Stored.typed x.property ok
  exact total_attributes_data_writable_1 _ ok v w b c eq

theorem setWritable (x : E .t_attributes_data) (y : E .t_bool)
    (ok : x.val.ok = true) (clean : y.val.ok = true) :
    Safe (F.attributes_data_with_writable_2 x y) := by
  obtain ⟨v,w,b,c,eq⟩ := Stored.typed x.property ok
  exact total_attributes_data_with_writable_2 _ _ ok clean v w b c eq

theorem attach {P Q : Prop} (checked : P → Q) : P ↔ (P ∧ Q) :=
  ⟨fun p => ⟨p,checked p⟩,And.left⟩

theorem cases {P Q R S : Prop} (left : P ↔ Q) (right : R ↔ S) :
    (P ∨ R) ↔ (Q ∨ S) := or_congr left right

theorem binds {a : Ty} {P Q : E a → Prop} (checked : ∀ x, P x ↔ Q x) :
    (∃ x, P x) ↔ (∃ x, Q x) := exists_congr checked

/-- Even with a clean subject, a failed numeric candidate makes the
original inequality hold. Both nested operations fail on this candidate.
The revised execution test has no numeric candidate. -/
theorem oldNumberTest (v : E .t_value) (ok : v.val.ok = true) :
    ∃ n : E .t_number, n.val.ok = false ∧
      (v ≠ F.value_prim_1 (F.prim_number_1 n)) ∧
      ¬ Safe (F.value_prim_1 (F.prim_number_1 n)) ∧ ¬ Safe (F.prim_number_1 n) := by
  obtain ⟨n,bad⟩ := Rejected.number
  let p := F.prim_number_1 n
  have failed : p.val.ok = false := Rejected.propagate "prim_number" [n.val] (Rejected.head bad)
  have blocked : (F.value_prim_1 p).val.ok = false :=
    Rejected.propagate "value_prim" [p.val] (Rejected.head failed)
  refine ⟨n,bad,?_,fun h => Bool.false_ne_true (blocked.symm.trans h.2),
    fun h => Bool.false_ne_true (failed.symm.trans h.2)⟩
  intro eq
  rw [eq] at ok
  exact Bool.false_ne_true (blocked.symm.trans ok)

theorem separated (v : E .t_value) (ok : v.val.ok = true) (n : Values.Number)
    (number : v.val = .val (.primitive (.number n))) :
    (∃ candidate : E .t_number, v ≠ F.value_prim_1 (F.prim_number_1 candidate)) ∧
    Execution.Guard.singleItem v.val = false := by
  obtain ⟨w,_,ne,_⟩ := oldNumberTest v ok
  exact ⟨⟨w,ne⟩,by rw [number]; rfl⟩

/-- The first disjunct in the descriptor dispatch can stand on its own.
It would be incorrect to require all operands of the unused alternative. -/
theorem unusedDescriptor :
    ∃ a : E .t_attributes_data,
      (F.full_descriptor_undef_0 = F.full_descriptor_undef_0 ∨
        F.full_descriptor_undef_0 = F.full_descriptor_some_1 (F.attributes_data_of_1 a)) ∧
      ¬ Safe (F.attributes_data_of_1 a) := by
  obtain ⟨a,bad⟩ := Rejected.data
  exact ⟨a,Or.inl rfl,fun h =>
    Bool.false_ne_true (bad.symm.trans (Site.first (Site.inputs "attributes_data_of" [a.val] h.2)))⟩

end JsProof.JSCert.Typed.Matching
