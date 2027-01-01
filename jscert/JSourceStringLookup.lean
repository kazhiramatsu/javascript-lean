import JSourceStringDigits
import JSourceStringModel

/-! Derive the complete own lookup in both Lean calculi.
The premises describing the box correspond to those in
SourceStringRule.lookup. There is no precomputed child judgment. -/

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

def ByteIndex.asString (s : Text) (valid : Text.Valid s) : E .t_string :=
  ⟨units s,.utf16 s valid⟩

def ByteIndex.Returns (cfg : Input) (cx : E .t_execution_ctx)
    (st : E .t_state) (obj : E .t_object_loc) (i : Nat) (d : Option Descriptor) : Prop :=
  let key := ByteIndex.spelling i
  key.val = units (ByteIndex.digits i) ∧
  ∃ out : E (.reply .t_full_descriptor),
    Typed.Derives cfg (.spec st cx (F.spec_object_get_own_prop_2 obj key) out) ∧
    Execution.Derives cfg (.spec st cx (F.spec_object_get_own_prop_2 obj key) out) ∧
    out.val = .node "specret_val" [st.val,readDescriptor d]

theorem ByteIndex.Corresponds.lookup {s : Text} {i : Nat} {d : Option Descriptor}
    (h : ByteIndex.Corresponds s i d) (arith : ByteIndex.Arithmetic i)
    (cfg : Input) (cx : E .t_execution_ctx) {st : E .t_state} {obj : E .t_object_loc}
    (safe : st.val.ok = true)
    (method : holds (F.object_method_4 F.object_get_own_prop__0 st obj F.builtin_get_own_prop_string_0))
    (missing : holds (F.object_property_4 st obj (ByteIndex.spelling i) F.None_0))
    (boxed : holds (F.object_prim_value_3 st obj (ByteIndex.asString s h.valid))) :
    ByteIndex.Returns cfg cx st obj i d := by
  let x := ByteIndex.asString s h.valid
  let key := ByteIndex.spelling i
  let idx := ByteIndex.integer i
  let len := ByteIndex.integer s.length
  have lengthEq : len = F.String_length_1 x :=
    Subtype.ext (stringLength (s := x) (u := s) rfl).symm
  have dret : F.dret_2 st F.full_descriptor_undef_0 = F.ret_2 st F.full_descriptor_undef_0 := by
    apply Subtype.ext
    change op {} "dret" [st.val,atom "full_descriptor_undef"] =
      op {} "ret" [st.val,atom "full_descriptor_undef"]
    simp only [op,atom,safe,T.ok,List.all_cons,List.all_nil]
    rfl
  obtain ⟨legacy,checked⟩ := ByteIndex.convert arith cfg st cx
  obtain ⟨out,old,run,eq⟩ := h.realized cfg st cx safe
  refine ⟨ByteIndex.key arith,out,?_,?_,eq⟩
  · have plain := Typed.Derives.red_spec_object_get_own_prop_1_default st cx obj key _ _
      missing (Typed.Derives.red_spec_object_get_own_prop_2_none (cfg := cfg) st cx obj key)
    rw [dret] at plain
    have tail := Typed.Derives.red_spec_object_get_own_prop_string_5 st st cx x idx len out
      lengthEq old
    have decoded := legacy.1
    exact Typed.Derives.red_spec_object_get_own_prop st cx obj key _ _ method
      (Typed.Derives.red_spec_object_get_own_prop_string st cx obj key _ _ plain
        (Typed.Derives.red_spec_object_get_own_prop_string_1_undef st st cx obj key _ _ decoded
          (Typed.Derives.red_spec_object_get_own_prop_string_2 st st cx obj key _ _ _ legacy.2
            (Typed.Derives.red_spec_object_get_own_prop_string_3_same st st cx obj x key _ boxed
              (Typed.Derives.red_spec_object_get_own_prop_string_4 st cx key x _ _ decoded tail)))))
  · have plain := Execution.Derives.red_spec_object_get_own_prop_1_default st cx obj key _ _
      missing (Execution.Derives.red_spec_object_get_own_prop_2_none (cfg := cfg) st cx obj key)
    rw [dret] at plain
    have tail := Execution.Derives.red_spec_object_get_own_prop_string_5 st st cx x idx len out
      lengthEq run
    have decoded := checked.1
    exact Execution.Derives.red_spec_object_get_own_prop st cx obj key _ _ method
      (Execution.Derives.red_spec_object_get_own_prop_string st cx obj key _ _ plain
        (Execution.Derives.red_spec_object_get_own_prop_string_1_undef st st cx obj key _ _ decoded
          (Execution.Derives.red_spec_object_get_own_prop_string_2 st st cx obj key _ _ _ checked.2
            (Execution.Derives.red_spec_object_get_own_prop_string_3_same st st cx obj x key _ boxed
              (Execution.Derives.red_spec_object_get_own_prop_string_4 st cx key x _ _ decoded tail)))))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.ByteIndex.Corresponds.lookup
