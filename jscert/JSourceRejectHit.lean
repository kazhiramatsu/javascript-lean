import JSourceRejectFields

/-! Reuse the ordinary stages for an existing descriptor. Recover the
    original state from the successful reply before testing the change. -/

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


theorem StringReject.finish (fixed : old.configurable = false)
    (run : Execution.Derives cfg (.expr st cx expr out))
    (code : expr.val = .node "spec_object_define_own_prop_2"
      [c,m,(HeapReplay.fields (.fresh v)).val,flag mode,answer st.val (.attr old)]) :
    StringReject.Outcome cfg st cx mode out := by
  cases at_spec_object_define_own_prop_2 run code (quiet rfl) with
  | red_spec_object_define_own_prop_2 _ post _ ptr k fields fail attrs ext _ probe next =>
    have h := (unwrap r790 code).2
    simp only [List.cons.injEq] at h
    obtain ⟨locEq,keyEq,descEq,failEq,retEq,_⟩ := h
    obtain ⟨stateEq,valueEq⟩ := read_answer retEq
    have same : post = st := Subtype.ext stateEq
    subst post
    have guard : op {} "object_extensible" [st.val,ptr.val,ext.val] = yes := probe
    have valid := Window.inputs (show (op {} "object_extensible" [st.val,ptr.val,ext.val]).ok = true
      by rw [guard]; simp [yes,flag,T.ok])
    have he : ext.val.ok = true := List.all_eq_true.mp valid _ (by simp)
    have args := node_inputs code
    simp only [List.all_cons,Bool.and_eq_true] at args
    apply StringReject.continue_hit (c:=c) (m:=m) (v:=v) (t:=ext.val) fixed next
    change op {} "spec_object_define_own_prop_3"
      [ptr.val,k.val,fields.val,fail.val,attrs.val,ext.val] = _
    rw [locEq,keyEq,descEq,failEq,valueEq]
    have hc : c.ok = true := locEq ▸ args.1
    have hm : m.ok = true := keyEq ▸ args.2.1
    exact node_eq r791 (by simp [hc,hm,HeapReplay.fields,he,T.ok,flag])

theorem StringReject.resume (fixed : old.configurable = false)
    (ext : E .t_bool) (check : holds (F.object_extensible_3 st l ext))
    (done : StringReject.Outcome cfg st cx mode out) :
    Execution.Derives cfg (.expr st cx
      (F.spec_object_define_own_prop_2_5 l key (HeapReplay.fields (.fresh v))
        (StringDefine.throwing mode) (F.ret_2 st (F.full_descriptor_some_1 (Field.attr old)))) out) :=
  .red_spec_object_define_own_prop_2 st st cx l key _ _ _ ext out check
    (.red_spec_object_define_own_prop_3_not_include st cx l key (Field.attr old) _ _ out ext
      (StringReject.excluded fixed v)
      (.red_spec_object_define_own_prop_4_reject st cx l key _ _ _ out
        (StringReject.conflict fixed v) (StringReject.raises done)))

theorem StringReject.reply (safe : st.val.ok = true) (old : Descriptor) :
    (F.ret_2 st (F.full_descriptor_some_1 (Field.attr old))).val =
      answer st.val (readDescriptor (some old)) := by
  change op {} "ret" [st.val,(F.full_descriptor_some_1 (Field.attr old)).val] = _
  rw [Field.full_value]
  exact compute_eq r486 (both_ok safe (by simp [T.ok])) rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.StringReject.finish
#print axioms JsProof.JSCert.Source.StringReject.resume
#print axioms JsProof.JSCert.Source.StringReject.reply
