import JSourceFields

/-! Two witness types changed when elaborating the translated binder list.
The guards force the raw witness in each case. We can recover those
witnesses without postulating that a coercion on faulty terms is injective.
JSourceCoercion.v checks these same positions on the original constructors. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
set_option Elab.async false

namespace JsProof.JSCert.Source
open Concrete

open Typed Objects Objects.Properties Erasure

open Total

def Binder.packA (raw : E .t_attributes_data) : E .t_descriptor := raw
def Binder.packL (raw : E .t_object_loc) : E .t_value := raw

def Binder.fresh (bconfig : E .t_bool) : E .t_attributes_data :=
  F.attributes_data_intro_4 F.undef_0 F.true_0 F.true_0 bconfig

theorem Binder.data_path (x : E .t_attributes_data) :
    Binder.packA x = F.descriptor_of_attributes_1 (F.attributes_data_of_1 x) := rfl

theorem Binder.location_path (x : E .t_object_loc) :
    Binder.packL x = F.value_object_1 x := rfl

theorem Binder.move_Anew (bconfig : E .t_bool) (d : E .t_descriptor) :
    d = F.attributes_data_intro_4 F.undef_0 F.true_0 F.true_0 bconfig ↔
    ∃ Anew : E .t_attributes_data, Anew = Binder.fresh bconfig ∧ d = Binder.packA Anew := by
  constructor
  · exact fun h => ⟨_,rfl,h⟩
  · rintro ⟨_,rfl,h⟩
    exact h

theorem Binder.move_lv (lo : E .t_object_loc) (v : E .t_value) :
    v = lo ↔ ∃ lv : E .t_object_loc, lv = lo ∧ v = Binder.packL lv := by
  constructor
  · exact fun h => ⟨_,rfl,h⟩
  · rintro ⟨_,rfl,h⟩
    exact h

theorem Binder.recover_Anew (bconfig : E .t_bool) (P : E .t_descriptor → Prop) :
    (∃ d : E .t_descriptor, d = Binder.packA (Binder.fresh bconfig) ∧ P d) ↔
    ∃ Anew : E .t_attributes_data, Anew = Binder.fresh bconfig ∧ P (Binder.packA Anew) := by
  constructor
  · rintro ⟨d,h,hp⟩
    obtain ⟨raw,eq,rfl⟩ := (Binder.move_Anew bconfig d).mp h
    exact ⟨raw,eq,hp⟩
  · rintro ⟨raw,eq,hp⟩
    exact ⟨_,congrArg Binder.packA eq,hp⟩

theorem Binder.recover_lv (lo : E .t_object_loc) (P : E .t_value → Prop) :
    (∃ v : E .t_value, v = lo ∧ P v) ↔
    ∃ lv : E .t_object_loc, lv = lo ∧ P (Binder.packL lv) := by
  constructor
  · rintro ⟨v,h,hp⟩
    obtain ⟨raw,eq,rfl⟩ := (Binder.move_lv lo v).mp h
    exact ⟨raw,eq,hp⟩
  · rintro ⟨raw,eq,hp⟩
    exact ⟨_,congrArg Binder.packL eq,hp⟩

theorem Binder.raw_fields {b : E .t_bool} {c : Bool} (ok : b.val = flag c) :
    Binder.fresh b = Field.data .undef true true c := by
  apply Subtype.ext
  have prim : F.undef_0.val = Concrete.undef := by
    change op {} "undef" [] = _
    rw [routedCompute {} [] r1012 rfl]; rfl
  have val : (F.value_prim_1 F.undef_0).val = Concrete.undef := by
    change op {} "value_prim" [F.undef_0.val] = _
    rw [prim,routedCompute {} [Concrete.undef] r1016 (by simp [undef,T.ok])]; rfl
  change op {} "attributes_data_intro" [(F.value_prim_1 F.undef_0).val,yes,yes,b.val] = _
  rw [val,ok,routedCompute {} [Concrete.undef,yes,yes,flag c] r97
    (by simp [undef,yes,flag,T.ok])]
  cases c <;> rfl

theorem Binder.full_fields {b : E .t_bool} {c : Bool} (ok : b.val = flag c) :
    Binder.packA (Binder.fresh b) =
      Field.desc (Fields.full (.data .undef true true c)) := by
  rw [Binder.raw_fields ok]
  exact Field.as_full (.data .undef true true c)

theorem Binder.data_image (x : Objects.Value) (w e c : Bool) :
    Binder.packA (Field.data x w e c) = Field.desc (Fields.full (.data x w e c)) :=
  Field.as_full (.data x w e c)

theorem Binder.location_image {raw : E .t_object_loc} {i : Nat}
    (h : raw.val = loc i) : (Binder.packL raw).val = loc i := by
  change op {} "value_object" [raw.val] = _
  rw [h,routedCompute {} [loc i] r1015 (by simp [loc,T.ok])]
  rfl

theorem Binder.data_injective {x y : Objects.Value} {w e c w' e' c' : Bool}
    (eq : Binder.packA (Field.data x w e c) = Binder.packA (Field.data y w' e' c')) :
    x = y ∧ w = w' ∧ e = e' ∧ c = c' := by
  rw [Binder.data_image,Binder.data_image] at eq
  have fields := (T.fields.inj (congrArg Subtype.val eq))
  simp only [Fields.full,Fields.mk.injEq,Option.some.injEq,true_and] at fields
  obtain ⟨sameE,sameC,sameX,sameW,_⟩ := fields
  exact ⟨sameX,sameW,sameE,sameC⟩

theorem Binder.location_injective {x y : E .t_object_loc} {i j : Nat}
    (hx : x.val = loc i) (hy : y.val = loc j) (eq : Binder.packL x = Binder.packL y) :
    x = y := by
  have e := congrArg Subtype.val eq
  rw [Binder.location_image hx,Binder.location_image hy] at e
  exact Subtype.ext (hx.trans (e.trans hy.symm))


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Binder.data_path
#print axioms JsProof.JSCert.Source.Binder.location_path
#print axioms JsProof.JSCert.Source.Binder.move_Anew
#print axioms JsProof.JSCert.Source.Binder.move_lv
#print axioms JsProof.JSCert.Source.Binder.recover_Anew
#print axioms JsProof.JSCert.Source.Binder.recover_lv
#print axioms JsProof.JSCert.Source.Binder.raw_fields
#print axioms JsProof.JSCert.Source.Binder.full_fields
#print axioms JsProof.JSCert.Source.Binder.data_image
#print axioms JsProof.JSCert.Source.Binder.location_image
#print axioms JsProof.JSCert.Source.Binder.data_injective
#print axioms JsProof.JSCert.Source.Binder.location_injective
