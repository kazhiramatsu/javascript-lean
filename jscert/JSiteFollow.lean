import JSiteTypedReads

/-!
Forward evidence for child inputs. The object-put descriptor contains
only a value, with *absent* getter, setter and flag fields. The two
branch lemmas use a completed earlier guard plus its original, already
clean operand. No argument from the child being established is used.
-/
namespace JsProof.JSCert.Typed.Total.Site
open Concrete
set_option maxRecDepth 16000
set_option maxHeartbeats 3500000
set_option Elab.async false
set_option backward.match.sparseCases false

theorem onlyValue (v : E .t_value) (ok : v.val.ok = true) :
    Safe (F.descriptor_intro_6 (F.Some_1 v) F.None_0 F.None_0 F.None_0 F.None_0 F.None_0) := by
  obtain ⟨w,eq⟩ := Stored.typed v.property ok
  have supplied : readOpt T.value? (F.Some_1 v).val = some (some w) := by
    have h : (F.Some_1 v).val = present v.val :=
      by
        change op {} "Some" [v.val] = _
        have r := r70
        unfold route at r
        simp [op, r, ok, present]
    rw [h,eq]
    rfl
  have missing {a : Ty} {α : Type} (f : T → Option α) :
      readOpt f (@F.None_0 a).val = some none := by rw [noneVal]; rfl
  have nv := (@total_None_0 .t_value).2
  have nb := (@total_None_0 .t_bool).2
  exact total_descriptor_intro_6 _ _ _ _ _ _ (total_Some_1 _ ok).2 nb nv nv nb nb
    _ supplied _ (missing _) _ (missing _) _ (missing _) _ (missing _) _ (missing _)

theorem formalBinding (xs : E (.seq .t_value)) (head : E .t_value)
    (tail : E (.seq .t_value)) (ok : xs.val.ok = true)
    (split : (xs = F.nil_0 ∧ head = F.undef_0 ∧ tail = F.nil_0) ∨ xs = F.sym47 head tail) :
    head.val.ok = true ∧ tail.val.ok = true := by
  rcases split with ⟨_,h,t⟩|cons
  · rw [h,t]
    exact ⟨(total_value_prim_1 _ total_undef_0.2).2,total_nil_0.2⟩
  · rw [cons] at ok
    have both := inputs "::" [head.val,tail.val] ok
    exact ⟨first both,first (rest both)⟩

theorem freezeFields (original changed : E .t_attributes) (ok : original.val.ok = true)
    (split :
      (∃ a : E .t_attributes_data, original = F.attributes_data_of_1 a ∧
        changed = F.attributes_data_of_1 (choose (holds (F.attributes_data_writable_1 a))
          (F.attributes_data_with_writable_2 a F.false_0) a)) ∨
      (∃ a : E .t_attributes_accessor, original = F.attributes_accessor_of_1 a ∧
        changed = F.attributes_accessor_of_1 a)) :
    changed.val.ok = true := by
  rcases split with ⟨a,h,e⟩|⟨a,h,e⟩
  · rw [h] at ok
    rw [e]
    have clean := first (inputs "attributes_data_of" [a.val] ok)
    obtain ⟨v,w,b,c,eq⟩ := Stored.typed a.property clean
    have upd := total_attributes_data_with_writable_2 _ _ clean total_false_0.2 v w b c eq
    exact (total_attributes_data_of_1 _ (alternatives _ _ _ upd.2 clean)).2
  · rw [e,← h]
    exact ok

end JsProof.JSCert.Typed.Total.Site
