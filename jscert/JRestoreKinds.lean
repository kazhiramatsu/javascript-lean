import JRestoreScalar

/-! Typed witnesses for raw primitive, reference, return-value and
descriptor slots. Data and accessor slots are reconstructed from the
actual descriptor, with no type recovery assumption. -/
set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Restore
open Concrete Typed Erasure

open Objects Objects.Properties

inductive NameSort : String → String → Prop where
  | bool : NameSort "bool" "bool"
  | provide : NameSort "provide_this_flag" "bool"
  | strict : NameSort "strictness_flag" "bool"
  | string : NameSort "string" "string"
  | prop : NameSort "prop_name" "string"
  | className : NameSort "class_name" "string"
  | number : NameSort "number" "number"
  | object : NameSort "object_loc" "object"

theorem named {s kind : String} (v : Slot s) (tag : NameSort s kind) :
    v.val.ty = kind := by
  have h := v.property
  apply eq_of_beq
  cases tag <;> simp (disch := decide) only [sortOK,misses,ok v] at h <;> exact h

theorem namedPayload {s kind : String} (v : Slot s) (tag : NameSort s kind) :
    Payload v.val := by
  apply raw_payload (ok v)
  rw [named v tag]
  cases tag <;> decide

theorem valueKind (v : Slot "value") : v.val.ty ≠ "" := by
  have p := v.property
  simp (disch := decide) only [sortOK,misses,ok v] at p
  have h : (v.val.ty != "") = true := p
  simpa using h

theorem primKind (v : Slot "prim") : v.val.ty ≠ "" ∧ v.val.ty ≠ "object" := by
  have p := v.property
  simp only [sortOK,ok v] at p
  have h : (v.val.ty != "" && v.val.ty != "object") = true := p
  simpa using h

theorem value (v : Slot "value") (u : UTF16 v.val) :
    Has .t_value v.val := asValue _ (ok v) (valueKind v) u

theorem primitive (v : Slot "prim") (u : UTF16 v.val) :
    Has .t_prim v.val := asPrimitive _ (ok v) (primKind v).1 (primKind v).2 u

theorem ref_payload {x : T} (h : x.ok = true) (tag : x.tag = "ref") : Payload x := by
  refine ⟨h,by rw [tag]; decide,?_⟩
  intro i e
  rw [e] at tag
  exact (by decide : "" ≠ "ref") tag

theorem refSlot (v : Slot "ref") : Payload v.val := by
  have h := v.property
  simp only [sortOK,ok v] at h
  have t : (v.val.tag == "ref" && v.val.args.length == 3) = true := h
  simp only [Bool.and_eq_true] at t
  exact ref_payload (ok v) (eq_of_beq t.1)

theorem resultKinds (v : Slot "resvalue") :
    v.val = emptyRV ∨ v.val.ty ≠ "" ∨ v.val.tag = "ref" := by
  have p := v.property
  simp (disch := decide) only [sortOK,misses,ok v] at p
  have t : (v.val == emptyRV || v.val.ty != "" || v.val.tag == "ref") = true := p
  simpa [T.beq_iff,or_assoc] using t

theorem resultPayload (v : Slot "resvalue") : Payload v.val := by
  rcases resultKinds v with e|e|e
  · rw [e]; exact empty_payload
  · exact raw_payload (ok v) e
  · exact ref_payload (ok v) e

def ResultReady (x : T) : Prop := UTF16 x ∧ (x.tag = "ref" → Has .t_ref x)

theorem resultValue (v : Slot "resvalue") (h : ResultReady v.val) : Has .t_resvalue v.val := by
  have p := resultPayload v
  rcases resultKinds v with e|e|e
  · rw [e]; exact F.resvalue_empty_0.property
  · exact p.resvalue_value ▸ (F.resvalue_value_1 ⟨v.val,asValue _ (ok v) e h.1⟩).property
  · exact p.resvalue_ref ▸ (F.resvalue_ref_1 ⟨v.val,h.2 e⟩).property

theorem descriptor (v : Slot "descriptor") : Has .t_descriptor v.val := by
  have h := v.property
  simp (disch := decide) only [sortOK,misses,ok v] at h
  rcases v with ⟨x,_⟩
  cases x with
  | fields d => exact .fields d
  | _ => exact False.elim (Bool.false_ne_true h)

theorem attrPayload (d : Descriptor) : Payload (.attr d) :=
  ⟨by simp [T.ok],by exact (by decide : "" ≠ "res"),fun _ => nofun⟩

theorem attrType (d : Descriptor) : Has .t_attributes (.attr d) := by
  have p := attrPayload d
  cases d with
  | data v w e c =>
    exact p.attributes_data_of ▸ (F.attributes_data_of_1 ⟨_,.data v w e c⟩).property
  | accessor g s e c =>
    exact p.attributes_accessor_of ▸ (F.attributes_accessor_of_1 ⟨_,.accessor g s e c⟩).property

theorem attributes (v : Slot "attributes") : Has .t_attributes v.val ∧ Payload v.val := by
  have h := v.property
  simp (disch := decide) only [sortOK,misses,ok v] at h
  rcases v with ⟨x,_⟩
  cases x with
  | attr d => exact ⟨attrType d,attrPayload d⟩
  | _ => exact False.elim (Bool.false_ne_true h)

theorem data (v : Slot "attributes_data") : Has .t_attributes_data v.val ∧ Payload v.val := by
  have h := v.property
  simp (disch := decide) only [sortOK,misses,ok v] at h
  rcases v with ⟨x,_⟩
  cases x with
  | attr a =>
    cases a with
    | data v w e c => exact ⟨.data v w e c,attrPayload _⟩
    | _ => exact False.elim (Bool.false_ne_true h)
  | _ => exact False.elim (Bool.false_ne_true h)

theorem accessor (v : Slot "attributes_accessor") :
    Has .t_attributes_accessor v.val ∧ Payload v.val := by
  have h := v.property
  simp (disch := decide) only [sortOK,misses,ok v] at h
  rcases v with ⟨x,_⟩
  cases x with
  | attr a =>
    cases a with
    | accessor g s e c => exact ⟨.accessor g s e c,attrPayload _⟩
    | _ => exact False.elim (Bool.false_ne_true h)
  | _ => exact False.elim (Bool.false_ne_true h)

/-- The old test checks the tag of an absent descriptor, but not its arity. -/
theorem full (v : Slot "full_descriptor") (arity : v.val.args = []) :
    Has .t_full_descriptor v.val := by
  have h := v.property
  simp (disch := decide) only [sortOK,misses,ok v] at h
  rcases v with ⟨x,_⟩
  cases x with
  | attr d =>
    change Has .t_full_descriptor (.attr d)
    rw [← (attrPayload d).full_descriptor_some]
    exact (F.full_descriptor_some_1 ⟨_,attrType d⟩).property
  | node k xs =>
    have t : (k == "full_descriptor_undef") = true := h
    have e : k = "full_descriptor_undef" := eq_of_beq t
    have nil : xs = [] := arity
    subst k; subst xs; exact F.full_descriptor_undef_0.property
  | _ => exact False.elim (Bool.false_ne_true h)

end JsProof.JSCert.Restore

#print axioms JsProof.JSCert.Restore.named
#print axioms JsProof.JSCert.Restore.namedPayload
#print axioms JsProof.JSCert.Restore.valueKind
#print axioms JsProof.JSCert.Restore.primKind
#print axioms JsProof.JSCert.Restore.value
#print axioms JsProof.JSCert.Restore.primitive
#print axioms JsProof.JSCert.Restore.ref_payload
#print axioms JsProof.JSCert.Restore.refSlot
#print axioms JsProof.JSCert.Restore.resultKinds
#print axioms JsProof.JSCert.Restore.resultPayload
#print axioms JsProof.JSCert.Restore.resultValue
#print axioms JsProof.JSCert.Restore.descriptor
#print axioms JsProof.JSCert.Restore.attrPayload
#print axioms JsProof.JSCert.Restore.attrType
#print axioms JsProof.JSCert.Restore.attributes
#print axioms JsProof.JSCert.Restore.data
#print axioms JsProof.JSCert.Restore.accessor
#print axioms JsProof.JSCert.Restore.full
