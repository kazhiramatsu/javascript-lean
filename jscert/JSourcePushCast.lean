import JSourcePushRead

/-! A successful property read supplies both the value and post-state
    for ToUint32. Only this conversion result can reach the push loop. -/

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

variable {cfg : Input} {st post : E .t_state} {cx : E .t_execution_ctx}
  {out : E .t_out} {i : Nat} {word : Text} {strict dot : Bool}
  {key : E .t_string} {e : E .t_expr} {l : E .t_object_loc}
  {desc : Descriptor} {x : E .t_value} {v : Objects.Value}

open Typed.Invariant.Script.PushSteps
variable {n j : Nat} {addr : E .t_object_loc} {expr : E .t_ext_expr}
  {integer : E .t_int} {number : E .t_number} {ans : E (.reply .t_int)}
  {req : E (.request .t_int)} {o : Object} {c m : T}

theorem Push.cast (ok : StateOK post.val) (ptr : l.val.ok = true) (value : x.val = .val v) :
    Execution.Derives cfg (.expr st cx
      (F.spec_call_array_proto_push_2_3 l F.nil_0 (F.out_ter_2 post x)) out) ↔
    ∃ ans, Execution.Derives cfg (.spec post cx (F.spec_to_uint32_1 x) ans) ∧
      Execution.Derives cfg (.expr post cx (F.spec_call_array_proto_push_3_3 l F.nil_0 ans) out) := by
  refine ⟨?_,fun ⟨_,convert,next⟩ => .red_spec_call_array_proto_push_2 _ _ _ _ _ _ _ _ convert next⟩
  intro run
  have code : (F.spec_call_array_proto_push_2_3 l F.nil_0 (F.out_ter_2 post x)).val =
      .node "spec_call_array_proto_push_2" [l.val,nilV,normalOut post.val (.val v)] := by
    change op {} _ [l.val,(@F.nil_0 .t_value).val,(F.out_ter_2 post x).val] = _
    rw [PropertyRef.out_eq ok.clean value,Accessor.empty_args]
    exact node_eq r578 (by simp [ptr,atom,T.ok,PropertyRef.normal_clean ok.clean v,nilV])
  generalize F.spec_call_array_proto_push_2_3 l F.nil_0 (F.out_ter_2 post x) = term at code run
  cases at_spec_call_array_proto_push_2 run code (PropertyRef.quiet_result rfl) with
  | red_spec_call_array_proto_push_2 _ now _ base argv val result _ convert next =>
    obtain ⟨addr,args,input⟩ := triple (unwrap r578 code).2
    obtain ⟨time,item⟩ := PropertyRef.out_received (t:=now) (x:=val) input
    rw [show now = post from Subtype.ext time] at convert next
    rw [show val = x from Subtype.ext (item.trans value.symm)] at convert
    rw [show base = l from Subtype.ext addr,
      show argv = F.nil_0 from Subtype.ext (args.trans Accessor.empty_args.symm)] at next
    exact ⟨_,convert,next⟩

theorem Push.start_loop (ok : StateOK post.val) (ptr : l.val.ok = true)
    (clean : integer.val.ok = true) :
    Execution.Derives cfg (.expr st cx
      (F.spec_call_array_proto_push_3_3 l F.nil_0 (F.ret_2 post integer)) out) ↔
    Execution.Derives cfg (.expr post cx
      (F.spec_call_array_proto_push_4_3 l F.nil_0 integer) out) := by
  refine ⟨?_,.red_spec_call_array_proto_push_3 _ _ _ _ _ _ _⟩
  intro run
  have code : (F.spec_call_array_proto_push_3_3 l F.nil_0 (F.ret_2 post integer)).val =
      .node "spec_call_array_proto_push_3" [l.val,nilV,answer post.val integer.val] := by
    change op {} _ [l.val,(@F.nil_0 .t_value).val,op {} "ret" [post.val,integer.val]] = _
    rw [Accessor.empty_args,compute_eq (v:=answer post.val integer.val) r486 (both_ok ok.clean clean) rfl]
    exact node_eq r579 (by simp [ptr,atom,nilV,T.ok,answer,ok.clean,clean])
  generalize F.spec_call_array_proto_push_3_3 l F.nil_0 (F.ret_2 post integer) = term at code run
  cases at_spec_call_array_proto_push_3 run code (Script.Global.quiet rfl) with
  | red_spec_call_array_proto_push_3 _ now _ base argv val _ next =>
    obtain ⟨addr,args,input⟩ := triple (unwrap r579 code).2
    obtain ⟨time,item⟩ := read_answer input
    rw [show base = l from Subtype.ext addr,show now = post from Subtype.ext time,
      show argv = F.nil_0 from Subtype.ext (args.trans Accessor.empty_args.symm),
      show val = integer from Subtype.ext item] at next
    exact next

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.cast
#print axioms JsProof.JSCert.Source.Push.start_loop
