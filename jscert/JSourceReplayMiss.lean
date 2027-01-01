import JSourceReplayGuard

/-! When the getter sees no ordinary property and the absolute
ToInt32 spelling differs, both calculi stop at the same missing
descriptor. This includes non-numeric keys and wrapping indices. -/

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


def StringReplay.LookupAt (st : E .t_state) (obj : E .t_object_loc)
    (name : Text) (d : Option Descriptor) : Prop :=
  ∀ (cfg : Input) (cx : E .t_execution_ctx),
    ∃ (key : E .t_string) (out : E (.reply .t_full_descriptor)),
      key.val = units name ∧
      Typed.Derives cfg (.spec st cx (F.spec_object_get_own_prop_2 obj key) out) ∧
      Execution.Derives cfg (.spec st cx (F.spec_object_get_own_prop_2 obj key) out) ∧
      out.val = .node "specret_val" [st.val,readDescriptor d]

structure StringReplay.Lookup (s name : Text) (d : Option Descriptor) : Prop where
  valid : Text.Valid s
  allocated : (F.object_alloc_2 F.state_initial_0 (ByteIndex.boxed s valid)).val =
    pair (ByteIndex.location s valid).val (ByteIndex.state s valid).val
  paired : StringReplay.LookupAt (ByteIndex.state s valid) (ByteIndex.location s valid) name d

theorem StringReplay.matched {p : Setup} {name : Text} {i : Nat}
    {v : Datum} {d : Option Descriptor}
    (key : Key.string name = Assign.indexKey i) (h : ByteIndex.Matched p i v d) :
    StringReplay.Lookup p.text name d := by
  refine ⟨h.valid,h.allocated,fun cfg cx => ?_⟩
  obtain ⟨digits,out,seen⟩ := h.paired cfg cx
  have eq : name = ByteIndex.digits i := Key.string.inj key
  exact ⟨ByteIndex.spelling i,out,eq.symm ▸ digits,seen⟩

theorem StringReplay.converted (key : E .t_string) (cfg : Input)
    (st : E .t_state) (cx : E .t_execution_ctx) :
    let left := Judgment.spec st cx (F.spec_to_int32_1 key) (F.ret_2 st (StringReplay.cast key))
    let right := Judgment.expr st cx (F.spec_to_string_1 (F.abs_1 (StringReplay.cast key)))
      (F.out_ter_2 st (StringReplay.round key))
    (Typed.Derives cfg left ∧ Typed.Derives cfg right) ∧
    (Execution.Derives cfg left ∧ Execution.Derives cfg right) := by
  intro left right
  refine ⟨⟨?_,Typed.Derives.red_spec_to_string_prim st cx _ _ rfl⟩,
    ⟨?_,Execution.Derives.red_spec_to_string_prim st cx _ _ rfl⟩⟩
  · exact Typed.Derives.red_spec_to_int32 st cx _ _ _
      (Typed.Derives.red_spec_to_number_prim st cx _ _ rfl)
      (Typed.Derives.red_spec_to_int32_1 st st cx _)
  · exact Execution.Derives.red_spec_to_int32 st cx _ _ _
      (Execution.Derives.red_spec_to_number_prim st cx _ _ rfl)
      (Execution.Derives.red_spec_to_int32_1 st st cx _)

theorem StringReplay.absence_at {st : E .t_state} {obj : E .t_object_loc} {name : Text}
    (word : Text.Valid name) (test : StringReplay.different name = true)
    (safe : st.val.ok = true)
    (method : holds (F.object_method_4 F.object_get_own_prop__0 st obj F.builtin_get_own_prop_string_0))
    (miss : holds (F.object_property_4 st obj (ByteIndex.asString name word) F.None_0)) :
    StringReplay.LookupAt st obj name none := by
  let key := ByteIndex.asString name word
  let out := F.ret_2 st F.full_descriptor_undef_0
  have ne : key ≠ StringReplay.round key :=
    (StringReplay.different_iff (k := name) (key := key) rfl).mp test
  have dret : F.dret_2 st F.full_descriptor_undef_0 = out := by
    apply Subtype.ext
    change op {} "dret" [st.val,atom "full_descriptor_undef"] =
      op {} "ret" [st.val,atom "full_descriptor_undef"]
    simp only [op,atom,safe,T.ok,List.all_cons,List.all_nil]
    rfl
  intro cfg cx
  obtain ⟨legacy,checked⟩ := StringReplay.converted key cfg st cx
  refine ⟨key,out,rfl,?_,?_,?_⟩
  · have plain := Typed.Derives.red_spec_object_get_own_prop_1_default st cx obj key _ _
      miss (Typed.Derives.red_spec_object_get_own_prop_2_none (cfg := cfg) st cx obj key)
    rw [dret] at plain
    exact Typed.Derives.red_spec_object_get_own_prop st cx obj key _ _
      method
      (Typed.Derives.red_spec_object_get_own_prop_string st cx obj key _ _ plain
        (Typed.Derives.red_spec_object_get_own_prop_string_1_undef st st cx obj key _ _ legacy.1
          (Typed.Derives.red_spec_object_get_own_prop_string_2 st st cx obj key _ _ _ legacy.2
            (Typed.Derives.red_spec_object_get_own_prop_string_3_different st st cx obj _ _ ne))))
  · have plain := Execution.Derives.red_spec_object_get_own_prop_1_default st cx obj key _ _
      miss (Execution.Derives.red_spec_object_get_own_prop_2_none (cfg := cfg) st cx obj key)
    rw [dret] at plain
    exact Execution.Derives.red_spec_object_get_own_prop st cx obj key _ _
      method
      (Execution.Derives.red_spec_object_get_own_prop_string st cx obj key _ _ plain
        (Execution.Derives.red_spec_object_get_own_prop_string_1_undef st st cx obj key _ _ checked.1
          (Execution.Derives.red_spec_object_get_own_prop_string_2 st st cx obj key _ _ _ checked.2
            (Execution.Derives.red_spec_object_get_own_prop_string_3_different st st cx obj _ _ ne))))
  · change op {} "ret" [st.val,atom "full_descriptor_undef"] = _
    simp only [op,atom,safe,T.ok,List.all_cons,List.all_nil]
    rfl

theorem StringReplay.absence {s name : Text} (valid : Text.Valid s) (word : Text.Valid name)
    (test : StringReplay.different name = true) :
    StringReplay.Lookup s name none :=
  ⟨valid,ByteIndex.allocated s valid,
    StringReplay.absence_at word test (ByteIndex.clean s) (ByteIndex.property_method s valid)
      (ByteIndex.ordinary_miss s valid (name := name) rfl)⟩


end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringReplay.matched
#print axioms JsProof.JSCert.Source.StringReplay.converted
#print axioms JsProof.JSCert.Source.StringReplay.absence_at
#print axioms JsProof.JSCert.Source.StringReplay.absence
