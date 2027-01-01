import JSourceNamedPermit

/-! The successful write path uses the original dispatch rules in
    the same state as the variable reference, including the data
    descriptor chosen by DefineOwnProperty. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open JsProof.Test262

attribute [local irreducible] JsProof.JSCert.Concrete.op

open Typed.Invariant.Control Script
variable {cfg : Input} {st post : E .t_state} {mode w e c : Bool}
  {name word : Text} {v : Objects.Value} {i : Nat}

variable {p : StringAccess} {o : Objects.Object} {out : E .t_out}
  {cx : E .t_execution_ctx}
open Typed.Invariant.Script.Global hiding Key

theorem Named.Box.fresh_iff (h : Named.Box p st name c o) (free : Named.Free p o) :
    FreshDefine.Defines cfg st cx p.job.ptr p.job.key (.primitive p.job.value)
      (StringDefine.throwing mode) out ↔ out = F.out_ter_2 h.next F.true_0 := by
  rw [FreshDefine.dispatch h.layout.ready rfl (StringDefine.clean mode) (text_clean _)]
  exact FreshDefine.when_absent h.layout.ready rfl h.openObj p.job.name
    (StringDefine.clean mode) (fun z => h.blank free z)

theorem Named.Box.absent (h : Named.Box p st name c o) (free : Named.Free p o) :
    Execution.Derives cfg (.spec st cx (F.spec_object_get_prop_2 p.job.ptr p.job.key)
      (DataGet.missing st)) :=
  .red_spec_object_get_prop st cx p.job.ptr p.job.key _ _
    (DataGet.string h.layout.ready).property
    (.red_spec_object_get_prop_1_default st cx p.job.ptr p.job.key _ _
      ((h.blank free _).mpr rfl) h.parent_lookup)

theorem Named.Box.methods (h : Named.Box p st name c o) : Property.Methods st p.job.ptr := by
  constructor <;> rw [h.layout.ready.found] <;> rfl

theorem Named.Box.put (h : Named.Box p st name c o) (free : Named.Free p o)
    (cfg : Input) (cx : E .t_execution_ctx) (mode : Bool) :
    Execution.Derives cfg (.expr st cx (F.spec_object_put_4 p.job.ptr p.job.key
      (StringRef.rhs p.job) (StringDefine.throwing mode)) (F.out_void_1 h.next)) := by
  have state := h.root.table.state
  have ptr := h.layout.ready.pointer
  let b := StringDefine.throwing mode
  let value := Objects.Value.primitive p.job.value
  let l := p.job.ptr
  let key := p.job.key
  apply (PutAttempt.dispatch state ptr (text_clean _) h.methods (StringPut.clean value)
    (StringDefine.clean mode)).mpr
  refine ⟨has_method state ptr (node_eq (xs:=[]) r359 rfl) (node_eq (xs:=[]) r138 rfl)
    h.methods.put,F.out_ter_2 st F.true_0,
    ⟨has_method state ptr (node_eq (xs:=[]) r328 rfl) (node_eq (xs:=[]) r121 rfl)
      h.methods.can,_,(h.blank free _).mpr rfl,h.can_create⟩,?_⟩
  refine .red_spec_object_put_2_true st st cx _ l key _ b _ _ ((h.blank free _).mpr rfl) ?_
  refine .red_spec_object_put_3_not_data st st cx _ l key _ b (Field.access none none false false)
    _ _ F.full_descriptor_undef_0 (.inl rfl) (h.absent free) ?_
  rw [←(DataGet.empty state.clean).1]
  exact .red_spec_object_put_4_not_accessor_object st st cx F.full_descriptor_undef_0 l l key
    (StringPut.item value) b (Field.data value true true true) _ _ _ (.inl rfl)
    (StringAdd.fields value).symm ((h.fresh_iff free).mpr rfl)
    (.red_spec_object_put_5_return st h.next cx
      (F.resvalue_value_1 (F.value_prim_1 (F.prim_bool_1 F.true_0))))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Named.Box.fresh_iff
#print axioms JsProof.JSCert.Source.Named.Box.absent
#print axioms JsProof.JSCert.Source.Named.Box.methods
#print axioms JsProof.JSCert.Source.Named.Box.put
