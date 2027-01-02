import JSourcePushStart

/-! The length lookup runs on the actual this object. Its state,
    including any effects of reading length, feeds the numeric conversion. -/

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

theorem Push.read (ok : StateOK st.val) :
    Execution.Derives cfg (.expr st cx (F.spec_call_array_proto_push_1_2
      (F.out_ter_2 st (WithStmt.pointer n)) F.nil_0) out) ↔
    ∃ ret, Execution.Derives cfg (.expr st cx
      (F.spec_object_get_2 (WithStmt.pointer n) F.lit27) ret) ∧
      Execution.Derives cfg (.expr st cx (F.spec_call_array_proto_push_2_3
        (WithStmt.pointer n) F.nil_0 ret) out) := by
  refine ⟨?_,fun ⟨_,read,next⟩ => .red_spec_call_array_proto_push_1 _ _ _ _ _ _ _ read next⟩
  intro run
  let ret := F.out_ter_2 st (WithStmt.pointer n)
  have raw : ret.val = normalOut st.val (Heap.address n) :=
    PropertyRef.out_eq (x:=WithStmt.boxed n) (v:=.object (n+65536)) ok.clean
      (WithStmt.boxed_value n)
  have code : (F.spec_call_array_proto_push_1_2 ret F.nil_0).val =
      .node "spec_call_array_proto_push_1" [normalOut st.val (Heap.address n),nilV] := by
    change op {} _ [ret.val,(@F.nil_0 .t_value).val] = _
    rw [raw,Accessor.empty_args]
    exact node_eq r577 (both_ok
      (PropertyRef.normal_clean ok.clean (.object (n+65536))) (atom_clean _))
  generalize F.spec_call_array_proto_push_1_2 ret F.nil_0 = term at code run
  cases at_spec_call_array_proto_push_1 run code (PropertyRef.quiet_result rfl) with
  | red_spec_call_array_proto_push_1 _ now _ ptr argv _ result read next =>
    obtain ⟨input,args⟩ := pair_args (unwrap r577 code).2
    obtain ⟨time,pointer⟩ := WithStmt.read_out input
    have ref : ptr = WithStmt.pointer n := Subtype.ext (WithStmt.read_as r1015 rfl pointer)
    rw [show now = st from Subtype.ext time,ref] at read next
    rw [show argv = F.nil_0 from Subtype.ext (args.trans Accessor.empty_args.symm)] at next
    exact ⟨_,read,next⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.read
