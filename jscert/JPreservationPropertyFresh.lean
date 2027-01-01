import JPreservationPropertySet
import JPreservationGlobalInitial
import JSourceDefineOrdinary

/-!
Non-strict eval creates a deletable binding. For an ordinary extensible
object, the first write creates a writable, enumerable, configurable
data property with value undefined. A missing own entry alone would
not suffice; HasProperty must reach the end of the prototype chain.
-/
namespace JsProof.JSCert.Typed.Invariant.Property
open Concrete Total Total.Heap Window Control
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option backward.match.sparseCases false

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {s t l d m k x y z v old : T} {n : Nat}

open Script.Global (Expression quiet quiet_normal)
variable {cfg : Input} {st : St} {cx : Ctx} {e : Expression} {out : Out}
variable {free strict : Bool}

open JsProof.JSCert.Source
open Local (Response Query)
open Script.Global (method has_method DescriptorAt own_known atom_clean text_clean bit_out)
variable {word : Values.Text} {base : Objects.Value} {w enum conf : Bool}
  {addr : E .t_object_loc} {key : E .t_string}

open Script.Global (six false_bit)
variable {post : St} {val : E .t_value} {b : E .t_bool}

variable {item : Objects.Value} {obj : Objects.Object} {c : T}
open Objects (Descriptor)
open Objects.Properties (Fields)

open Script.Global (at_spec_env_record_has_binding at_spec_env_record_has_binding_1)
open Local (Place Asked)
variable {provide bit : Bool}

open Local (at_spec_env_record_create_mutable_binding at_spec_env_record_create_mutable_binding_1
  at_spec_env_record_create_set_mutable_binding at_spec_env_record_create_set_mutable_binding_1)


def blank := Descriptor.fresh Objects.Value.undef

def install := F.attributes_data_of_1
  (F.attributes_data_intro_4 (F.value_prim_1 F.undef_0) F.true_0 F.true_0 (Branch.bit true))

theorem installation : F.descriptor_of_attributes_1 install = HeapReplay.fields blank := by
  have introEq : F.attributes_data_intro_4 (F.value_prim_1 F.undef_0)
      F.true_0 F.true_0 (Branch.bit true) = Field.data .undef true true true := by
    apply Subtype.ext
    change op {} "attributes_data_intro"
      [(F.value_prim_1 F.undef_0).val,F.true_0.val,F.true_0.val,yes] = _
    rw [WithStmt.undef_value,on]
    exact compute_eq r97 (Catch.four_ok Catch.undef_clean (Branch.boolean_clean _)
      (Branch.boolean_clean _) (Branch.boolean_clean _)) rfl
  unfold install
  rw [introEq]
  exact Field.as_full blank

theorem throwing : F.throw_true_0.val = yes :=
  compute_eq (xs := []) r995 rfl rfl

structure Opening (cfg : Input) (st : St) (cx : Ctx)
    (addr : E .t_object_loc) (key : E .t_string) (post : St) : Prop where
  state : StateOK post.val
  missing : Response cfg st cx (.node "spec_object_has_prop" [addr.val,key.val])
    (normalOut st.val no)
  defined : ∀ {out}, Execution.Derives cfg (.expr st cx
    (F.spec_object_define_own_prop_4 addr key (F.descriptor_of_attributes_1 install)
      F.throw_true_0) out) ↔ out = F.out_ter_2 post F.true_0

theorem missing_property (state : StateOK st.val)
    (valid : Values.Text.Valid word) (chain : Script.Global.ChainMiss st.val word addr.val)
    (has : Script.Global.OrdinaryHas st.val addr.val) :
    Response cfg st cx (.node "spec_object_has_prop" [addr.val,units word])
      (normalOut st.val no) :=
  ⟨⟨F.spec_object_has_prop_2 addr (HeapReplay.key valid),Script.Global.notFound st,
      node_eq r841 (both_ok chain.here.valid (text_clean _)),Script.Global.notFound_result state,
      Script.Global.has_exists cfg cx state chain has rfl⟩,
    fun run input => Script.Global.has_missing state chain has run input⟩

theorem Opening.ordinary (heap : HeapReplay.Ready st addr obj c m)
    (valid : Values.Text.Valid word) (state : StateOK st.val)
    (chain : Script.Global.ChainMiss st.val word addr.val) (has : Script.Global.OrdinaryHas st.val addr.val)
    (ordinary : Ordinary obj c m) (extensible : obj.extensible = true) :
    Opening cfg st cx addr (HeapReplay.key valid) (heap.put valid blank) := by
  refine ⟨(state.put_data heap.found (v := .undef) (.primitive .undef) word true true true).1,
    missing_property state valid chain has,?_⟩
  intro out
  rw [installation]
  exact FreshDefine.ordinary (strict := F.throw_true_0) (v := .undef)
    heap state chain.here ordinary.define extensible valid
    (by rw [throwing]; exact Branch.boolean_clean _) rfl

theorem opening_tail (state : StateOK t) (run : Execution.Derives cfg (.expr st cx e out))
    (code : e.val = .node "spec_env_record_create_mutable_binding_3" [normalOut t yes]) :
    out.val = normalOut t emptyRV := by
  cases at_spec_env_record_create_mutable_binding_3 run code
      (quiet_normal rfl state (on_normal _)) with
  | red_spec_env_record_create_mutable_binding_obj_3 _ next _ token =>
    have raw := Shape.read_slot token.property (on_normal t) state (singleton (unwrap r698 code).2)
    change op {} "out_void" [next.val] = _
    rw [raw.1]
    exact Catch.void_eq state

end JsProof.JSCert.Typed.Invariant.Property
