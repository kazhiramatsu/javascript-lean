import JSourceRejectRoute
import JSourceFieldsHead

/-! Requesting a configurable fresh data descriptor necessarily
    changes any non-configurable entry. The first rejection test is
    therefore decisive, independently of the old value or field kind. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4200000
set_option maxRecDepth 19000
set_option Elab.async false
set_option autoImplicit false

namespace JsProof.JSCert.Source
open Concrete Typed Values
open Objects hiding readDescriptor
open Typed.Total Typed.Total.Heap Typed.Invariant Typed.Invariant.Window
open Typed.Invariant.Script.Global hiding Key
open Typed.Invariant.Control Typed.Routing
open Restore (readDescriptor sampleClass methodEntry)

attribute [local irreducible] JsProof.JSCert.Concrete.op

variable {cfg : Input} {st : E .t_state} {cx : E .t_execution_ctx}
  {l : E .t_object_loc} {key : E .t_string} {o : Object} {c m t : T}
  {v : Objects.Value} {str word : Text} {r : Getter}
  {out : E .t_out} {d : Option Descriptor}

open Typed.Invariant.Script.DefineSteps

variable {expr : E .t_ext_expr} {strict : E .t_bool}

open Typed.Invariant.Script.RejectSteps
variable {mode : Bool} {old : Descriptor}


theorem StringReject.excluded (fixed : old.configurable = false) (v : Objects.Value) :
    ¬ holds (F.descriptor_contains_2 (Field.attr old) (HeapReplay.fields (.fresh v))) := by
  change ¬ holds (F.descriptor_contains_2 (Field.attr old) (Field.desc _))
  rw [Field.includes_iff]
  intro inc
  have cfg := (Bool.and_eq_true_iff.mp inc).2
  cases old with
  | data _ _ _ c | accessor _ _ _ c =>
    change c = false at fixed
    subst c
    cases cfg

theorem StringReject.conflict (fixed : old.configurable = false) (v : Objects.Value) :
    holds (F.attributes_change_enumerable_on_non_configurable_2
      (Field.attr old) (HeapReplay.fields (.fresh v))) := by
  change holds (F.attributes_change_enumerable_on_non_configurable_2
    (Field.attr old) (Field.desc (Objects.Properties.Fields.full (.fresh v))))
  rw [holds,Field.flags_op,Field.reflags,fixed]
  rfl

theorem StringReject.reject (fixed : old.configurable = false)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_define_own_prop_4"
      [c,m,.attr old,(HeapReplay.fields (.fresh v)).val,flag mode]) :
    StringReject.Outcome cfg st cx mode out := by
  cases at_spec_object_define_own_prop_4 run code (quiet rfl) with
  | red_spec_object_define_own_prop_4_reject _ _ _ _ _ _ fail _ _ next =>
    have h := (unwrap r792 code).2
    simp only [List.cons.injEq] at h
    apply StringReject.result next
    change op {} "spec_object_define_own_prop_reject" [fail.val] = _
    rw [h.2.2.2.2.1]
    exact node_eq r823 (by simp [flag,T.ok])
  | red_spec_object_define_own_prop_4_not_reject _ _ _ _ attr fields _ _ guard _ =>
    have h := (unwrap r792 code).2
    simp only [List.cons.injEq] at h
    have same : attr = Field.attr old := Subtype.ext (h.2.2.1.trans (Field.attr_val _).symm)
    have desc : fields = HeapReplay.fields (.fresh v) := Subtype.ext h.2.2.2.1
    subst attr fields
    exact (guard (StringReject.conflict fixed v)).elim

theorem StringReject.continue_hit (fixed : old.configurable = false)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_define_own_prop_3"
      [c,m,(HeapReplay.fields (.fresh v)).val,flag mode,.attr old,t]) :
    StringReject.Outcome cfg st cx mode out := by
  cases at_spec_object_define_own_prop_3 run code (quiet rfl) with
  | red_spec_object_define_own_prop_3_undef_false
  | red_spec_object_define_own_prop_3_undef_true =>
    have h := (unwrap r791 code).2
    simp only [List.cons.injEq] at h
    have bad : missing = T.attr old := missing_node.symm.trans h.2.2.2.2.1
    cases bad
  | red_spec_object_define_own_prop_3_includes _ _ _ _ attr fields _ _ includes =>
    have h := (unwrap r791 code).2
    simp only [List.cons.injEq] at h
    have same : attr = Field.attr old := Field.raw_value h.2.2.2.2.1
    have desc : fields = HeapReplay.fields (.fresh v) := Subtype.ext h.2.2.1
    subst attr fields
    exact (StringReject.excluded fixed v includes).elim
  | red_spec_object_define_own_prop_3_not_include _ _ ptr k attr fields fail _ _ _ step =>
    have h := (unwrap r791 code).2
    simp only [List.cons.injEq] at h
    have same : attr = Field.attr old := Field.raw_value h.2.2.2.2.1
    have args := node_inputs code
    simp only [List.all_cons,Bool.and_eq_true] at args
    apply StringReject.reject (c:=c) (m:=m) (v:=v) fixed step
    change op {} "spec_object_define_own_prop_4"
      [ptr.val,k.val,attr.val,fields.val,fail.val] = _
    rw [h.1,h.2.1,same,Field.attr_val,h.2.2.1,h.2.2.2.1]
    have hc : c.ok = true := h.1 ▸ args.1
    have hm : m.ok = true := h.2.1 ▸ args.2.1
    exact node_eq r792 (by simp [hc,hm,HeapReplay.fields,T.ok,flag])

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringReject.excluded
#print axioms JsProof.JSCert.Source.StringReject.conflict
#print axioms JsProof.JSCert.Source.StringReject.reject
#print axioms JsProof.JSCert.Source.StringReject.continue_hit
