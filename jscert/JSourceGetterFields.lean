import JSourceGetOnlyResult
import JSourceCoercionRun
import JSourceGetterSelect

/-! Invert the descriptor tag before projecting a getter. The stored
    setter and both attributes can vary independently of the call. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global Typed.Invariant.Script.GetSteps
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m addr x y t : T}
  {v : Objects.Value} {w e f : Bool} {str word : Text}
  {q : GetRequest} {r : Getter} {p : Expression} {out : E .t_out}
  {d : Option Descriptor}

variable {parent : Option Nat} {desc : Descriptor} {i : Nat}
variable {g setter : Option Nat} {receiver : E .t_value} {fn : E .t_object_loc}


theorem Accessor.no_data (a : E .t_attributes_data) :
    op {} "full_descriptor_some" [(F.attributes_data_of_1 a).val] ≠
      readDescriptor (some (.accessor g setter e f)) := by
  intro eq
  obtain ⟨desc,found,cast⟩ := UniqueGet.some_shape _ eq
  cases found
  have clean := single_arg (show (op {} "attributes_data_of" [a.val]).ok = true by
    change (F.attributes_data_of_1 a).val.ok = true
    rw [cast]; simp [T.ok])
  obtain ⟨value,writable,enum,conf,shape⟩ := Stored.typed a.property clean
  have raw : (F.attributes_data_of_1 a).val = a.val :=
    compute_eq r100 (single_ok clean) rfl
  rw [raw,shape] at cast
  cases cast

theorem Accessor.descriptor (a : E .t_attributes_accessor)
    (eq : op {} "full_descriptor_some" [(F.attributes_accessor_of_1 a).val] =
      readDescriptor (some (.accessor g setter e f))) :
    a = Field.access g setter e f := by
  obtain ⟨desc,found,cast⟩ := UniqueGet.some_shape _ eq
  cases found
  have clean := single_arg (show (op {} "attributes_accessor_of" [a.val]).ok = true by
    change (F.attributes_accessor_of_1 a).val.ok = true
    rw [cast]; simp [T.ok])
  have raw : (F.attributes_accessor_of_1 a).val = a.val :=
    compute_eq r89 (single_ok clean) rfl
  exact Subtype.ext (raw.symm.trans cast)

theorem Accessor.dret (ok : st.val.ok = true) (g setter : Option Nat) (e f : Bool) :
    F.dret_2 st (F.full_descriptor_some_1 (F.attributes_accessor_of_1 (Field.access g setter e f))) =
      Inherited.reply st (some (.accessor g setter e f)) := by
  apply Subtype.ext
  rw [Inherited.represents ok]
  let a := Descriptor.accessor g setter e f
  change op {} "dret" [st.val,op {} "full_descriptor_some" [(Field.attr a).val]] = _
  have clean : (T.attr a).ok = true := by simp [T.ok]
  rw [Field.attr_val,compute_eq (v:=.attr a) r287 (single_ok clean) rfl]
  exact compute_eq r175 (both_ok ok clean) rfl

theorem Accessor.getter (g setter : Option Nat) (e f : Bool) :
    (F.attributes_accessor_get_1 (Field.access g setter e f)).val = acc g := by
  change op {} "attributes_accessor_get" [.attr (.accessor g setter e f)] = _
  exact compute_eq r87 (single_ok (by simp [T.ok])) rfl

theorem Accessor.undefined : (F.value_prim_1 F.undef_0).val = Concrete.undef := by
  change op {} "value_prim" [op {} "undef" []] = _
  rw [compute_eq (xs:=[]) (v:=Concrete.undef) r1012 rfl rfl]
  exact compute_eq r1016 (single_ok (by simp [Concrete.undef,T.ok])) rfl

theorem Accessor.pointer (fn : E .t_object_loc) (clean : (F.value_object_1 fn).val.ok = true) :
    ∃ i, fn = Binder.address i ∧ (F.value_object_1 fn).val = loc i := by
  have good := single_arg (show (op {} "value_object" [fn.val]).ok = true from clean)
  obtain ⟨i,raw⟩ := Stored.typed fn.property good
  exact ⟨i,Subtype.ext raw,Binder.location_image raw⟩

theorem Accessor.option_clean (g : Option Nat) : (acc g).ok = true := by
  cases g <;> simp [acc,loc,Concrete.undef,T.ok]

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Accessor.no_data
#print axioms JsProof.JSCert.Source.Accessor.descriptor
#print axioms JsProof.JSCert.Source.Accessor.dret
#print axioms JsProof.JSCert.Source.Accessor.getter
#print axioms JsProof.JSCert.Source.Accessor.undefined
#print axioms JsProof.JSCert.Source.Accessor.pointer
#print axioms JsProof.JSCert.Source.Accessor.option_clean
