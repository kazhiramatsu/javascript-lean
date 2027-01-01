import JEraseBase
import JGuardFacts

/-! Guard implications for the execution-to-reference direction.
The negative cases construct concrete old witnesses instead of silently
treating a rejected kind as an arbitrary existential. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Erasure.Repaired
open Concrete Typed Values

open Objects Objects.Properties

/-- An argument outside Object, null and undefined differs, in
particular, from this accepted object location. -/
def location : E .t_object_loc := ⟨loc 0,.objectId 0⟩

def number : E .t_number := ⟨num .posZero,.number _⟩

theorem wrongArguments {v : E .t_value} (bad : Execution.Guard.badArgArray v.val = true) :
    v ≠ F.value_prim_1 F.null_0 ∧
    v ≠ F.value_prim_1 F.undef_0 ∧ v ≠ F.value_object_1 location := by
  have p : Payload (loc 0) := ⟨by simp [loc,T.ok], by exact (by decide : "" ≠ "res"),fun _ => nofun⟩
  have a : (F.value_prim_1 F.null_0).val = nullV := (payload_literal .null).value_prim
  have b : (F.value_prim_1 F.undef_0).val = undef := (payload_literal .undef).value_prim
  have c : (F.value_object_1 location).val = loc 0 := p.value_object
  refine ⟨erase_ne.mpr ?_,erase_ne.mpr ?_,erase_ne.mpr ?_⟩
  · rw [a]
    intro e
    rw [e] at bad
    contradiction
  · rw [b]
    intro e
    rw [e] at bad
    contradiction
  · rw [c]
    intro e
    rw [e] at bad
    contradiction

theorem nonNumber {v : E .t_value} (one : Execution.Guard.singleItem v.val = true) :
    v ≠ F.value_prim_1 (F.prim_number_1 number) := by
  have p := payload_literal (.number .posZero)
  have e : (F.value_prim_1 (F.prim_number_1 number)).val = num .posZero := by
    change op {} "value_prim" [op {} "prim_number" [num .posZero]] = _
    rw [show op {} "prim_number" [num .posZero] = num .posZero from p.prim_number]
    exact p.value_prim
  apply erase_ne.mpr
  rw [e]
  exact Execution.Guard.singleItem_not_number _ one _

theorem notWritable {v : E .t_bool} (noWrite : v = F.false_0) : ¬ holds v := by
  rw [noWrite]
  change no ≠ yes
  exact nofun

theorem prototype_tags {x : T} (bad : Execution.Guard.prototype x = some false) :
    x.ok = true ∧ ("type_" ++ x.ty) ≠ "type_object" ∧ ("type_" ++ x.ty) ≠ "type_null" := by
  cases x with
  | val v =>
    cases v with
    | primitive d =>
      cases d <;> simp [Execution.Guard.prototype] at bad <;>
        exact ⟨by simp [T.ok],by simp only [T.ty]; decide,by simp only [T.ty]; decide⟩
    | _ => simp [Execution.Guard.prototype] at bad
  | _ => contradiction

theorem notPrototype {v : E .t_value} (bad : Execution.Guard.prototype v.val = some false) :
    F.type_of_1 v ≠ F.type_object_0 ∧ F.type_of_1 v ≠ F.type_null_0 := by
  obtain ⟨ok,h_obj,h_null⟩ := prototype_tags bad
  have k : (F.type_of_1 v).val = atom ("type_" ++ v.val.ty) := by
    change op {} "type_of" [v.val] = _
    simp only [op,ok,List.all_cons,List.all_nil]
    rfl
  refine ⟨erase_ne.mpr ?_,erase_ne.mpr ?_⟩
  · intro e
    exact h_obj (congrArg T.tag (k.symm.trans e))
  · intro e
    exact h_null (congrArg T.tag (k.symm.trans e))

theorem data_attribute (a : Descriptor) :
    op {} "attributes_is_data" [.attr a] = flag (Fields.full a).data := by
  have h : (T.attr a).ok = true := by simp [T.ok]
  simp only [op,h,List.all_cons,List.all_nil]
  rfl

theorem data_descriptor (d : Fields) :
    op {} "descriptor_is_data" [.fields d] = flag d.data := by
  have h : (T.fields d).ok = true := by simp [T.ok]
  simp only [op,h,List.all_cons,List.all_nil]
  rfl

theorem changed {a d : T} (flip : Execution.Guard.changesKind a d = true) :
    op {} "attributes_is_data" [a] ≠ op {} "descriptor_is_data" [d] := by
  cases a with
  | attr desc =>
    cases d with
    | fields desc' =>
      rw [data_attribute,data_descriptor]
      cases desc with
      | data =>
        have empty : desc'.data = false := by
          cases h : desc'.data
          · rfl
          · simp [Execution.Guard.changesKind,Fields.valid,h] at flip
        rw [empty]
        exact nofun
      | accessor =>
        have full : desc'.data = true := by
          simp only [Execution.Guard.changesKind,Bool.and_eq_true] at flip
          exact flip.2
        rw [full]
        exact nofun
    | _ => cases desc <;> contradiction
  | _ => contradiction

theorem differentKind {a : E .t_attributes} {d : E .t_descriptor}
    (flip : Execution.Guard.changesKind a.val d.val = true) :
    F.attributes_is_data_1 a ≠ F.descriptor_is_data_1 d :=
  erase_ne.mpr (changed flip)

end JsProof.JSCert.Erasure.Repaired

#print axioms JsProof.JSCert.Erasure.Repaired.wrongArguments
#print axioms JsProof.JSCert.Erasure.Repaired.nonNumber
#print axioms JsProof.JSCert.Erasure.Repaired.notWritable
#print axioms JsProof.JSCert.Erasure.Repaired.prototype_tags
#print axioms JsProof.JSCert.Erasure.Repaired.notPrototype
#print axioms JsProof.JSCert.Erasure.Repaired.data_attribute
#print axioms JsProof.JSCert.Erasure.Repaired.data_descriptor
#print axioms JsProof.JSCert.Erasure.Repaired.changed
#print axioms JsProof.JSCert.Erasure.Repaired.differentKind
