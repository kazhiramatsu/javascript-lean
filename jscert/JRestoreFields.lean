import JRestoreOperands

/-! Field extraction, descriptor conversion and accessor/data
switches. All results use the actual descriptor operations. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure

open Objects Objects.Properties

theorem rawFields (x : Slot "descriptor") : ∃ d, x.val = .fields d := by
  have h := x.property
  simp (disch := decide) only [sortOK,misses,ok x] at h
  rcases x with ⟨v,_⟩
  cases v with
  | fields d => exact ⟨d,rfl⟩
  | _ => exact False.elim (Bool.false_ne_true h)

theorem rawAttributes (x : Slot "attributes") : ∃ d, x.val = .attr d := by
  have h := x.property
  simp (disch := decide) only [sortOK,misses,ok x] at h
  rcases x with ⟨v,_⟩
  cases v with
  | attr d => exact ⟨d,rfl⟩
  | _ => exact False.elim (Bool.false_ne_true h)

theorem rawData (x : Slot "attributes_data") :
    ∃ v w e c, x.val = .attr (.data v w e c) := by
  have h := x.property
  simp (disch := decide) only [sortOK,misses,ok x] at h
  rcases x with ⟨v,_⟩
  cases v with
  | attr d =>
    cases d with
    | data v w e c => exact ⟨v,w,e,c,rfl⟩
    | _ => exact False.elim (Bool.false_ne_true h)
  | _ => exact False.elim (Bool.false_ne_true h)

theorem rawAccessor (x : Slot "attributes_accessor") :
    ∃ g s e c, x.val = .attr (.accessor g s e c) := by
  have h := x.property
  simp (disch := decide) only [sortOK,misses,ok x] at h
  rcases x with ⟨v,_⟩
  cases v with
  | attr d =>
    cases d with
    | accessor g s e c => exact ⟨g,s,e,c,rfl⟩
    | _ => exact False.elim (Bool.false_ne_true h)
  | _ => exact False.elim (Bool.false_ne_true h)

theorem dataField (x : Slot "descriptor") :
    Payload (op {} "attributes_data_of_descriptor" [x.val]) := by
  obtain ⟨f,e⟩ := rawFields x
  rw [e]
  have eq : op {} "attributes_data_of_descriptor" [.fields f] =
      .attr ({f with getter := none,setter := none} : Fields).complete := by
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [eq]
  exact attrPayload _

theorem accessorField (x : Slot "descriptor") :
    Payload (op {} "attributes_accessor_of_descriptor" [x.val]) := by
  obtain ⟨f,e⟩ := rawFields x
  rw [e]
  have eq : op {} "attributes_accessor_of_descriptor" [.fields f] =
      .attr (.accessor (f.getter.getD none) (f.setter.getD none)
        (f.enumerable.getD false) (f.configurable.getD false)) := by
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [eq]
  exact attrPayload _

theorem switchData (x : Slot "attributes_accessor") :
    Payload (op {} "attributes_data_of_attributes_accessor" [x.val]) := by
  obtain ⟨g,s,e,c,h⟩ := rawAccessor x
  have eq : op {} "attributes_data_of_attributes_accessor" [x.val] =
      .attr (.data .undef false e c) := by
    rw [h]
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [eq]
  exact attrPayload _

theorem switchAccessor (x : Slot "attributes_data") :
    Payload (op {} "attributes_accessor_of_attributes_data" [x.val]) := by
  obtain ⟨v,w,e,c,h⟩ := rawData x
  have eq : op {} "attributes_accessor_of_attributes_data" [x.val] =
      .attr (.accessor none none e c) := by
    rw [h]
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [eq]
  exact attrPayload _

theorem editedField (x : Slot "attributes_data") (y : Slot "value") :
    Payload (op {} "attributes_data_with_value" [x.val,y.val]) := by
  obtain ⟨v,w,e,c,h⟩ := rawData x
  obtain ⟨z,hz⟩ := boxed y
  have eq : op {} "attributes_data_with_value" [x.val,y.val] =
      .attr (Fields.merge {value := some z} (.data v w e c)) := by
    rw [h,hz]
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [eq]
  exact attrPayload _

theorem dataValue (x : Slot "attributes_data") :
    Boxed (op {} "attributes_data_value" [x.val]) := by
  obtain ⟨v,w,e,c,h⟩ := rawData x
  refine ⟨v,?_⟩
  rw [h]
  simp only [op,T.ok,List.all_cons,List.all_nil]
  rfl

theorem writableValue (x : Slot "attributes_data") :
    Boxed (op {} "attributes_data_writable" [x.val]) := by
  obtain ⟨v,w,e,c,h⟩ := rawData x
  refine ⟨.primitive (.flag w),?_⟩
  rw [h]
  simp only [op,T.ok,List.all_cons,List.all_nil]
  rfl

theorem accValue (a : Option Nat) : Boxed (acc a) := by
  cases a with
  | none => exact ⟨.undef,rfl⟩
  | some i => exact ⟨.object i,rfl⟩

theorem getValue (x : Slot "attributes_accessor") :
    Boxed (op {} "attributes_accessor_get" [x.val]) := by
  obtain ⟨g,s,e,c,h⟩ := rawAccessor x
  have eq : op {} "attributes_accessor_get" [x.val] = acc g := by
    rw [h]
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [eq]
  exact accValue _

theorem setValue (x : Slot "attributes_accessor") :
    Boxed (op {} "attributes_accessor_set" [x.val]) := by
  obtain ⟨g,s,e,c,h⟩ := rawAccessor x
  have eq : op {} "attributes_accessor_set" [x.val] = acc s := by
    rw [h]
    simp only [op,T.ok,List.all_cons,List.all_nil]
    rfl
  rw [eq]
  exact accValue _

theorem configurableValue (x : Slot "attributes") :
    Boxed (op {} "attributes_configurable" [x.val]) := by
  obtain ⟨d,h⟩ := rawAttributes x
  refine ⟨.primitive (.flag d.configurable),?_⟩
  rw [h]
  simp only [op,T.ok,List.all_cons,List.all_nil]
  rfl

theorem enumerableValue (x : Slot "attributes") :
    Boxed (op {} "attributes_enumerable" [x.val]) := by
  obtain ⟨d,h⟩ := rawAttributes x
  refine ⟨.primitive (.flag d.enumerable),?_⟩
  rw [h]
  simp only [op,T.ok,List.all_cons,List.all_nil]
  rfl

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.rawFields
#print axioms JsProof.JSCert.Restore.rawAttributes
#print axioms JsProof.JSCert.Restore.rawData
#print axioms JsProof.JSCert.Restore.rawAccessor
#print axioms JsProof.JSCert.Restore.dataField
#print axioms JsProof.JSCert.Restore.accessorField
#print axioms JsProof.JSCert.Restore.switchData
#print axioms JsProof.JSCert.Restore.switchAccessor
#print axioms JsProof.JSCert.Restore.editedField
#print axioms JsProof.JSCert.Restore.dataValue
#print axioms JsProof.JSCert.Restore.writableValue
#print axioms JsProof.JSCert.Restore.accValue
#print axioms JsProof.JSCert.Restore.getValue
#print axioms JsProof.JSCert.Restore.setValue
#print axioms JsProof.JSCert.Restore.configurableValue
#print axioms JsProof.JSCert.Restore.enumerableValue
