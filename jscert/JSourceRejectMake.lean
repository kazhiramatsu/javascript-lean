import JSourceRejectObject

/-! Construct and throw the newly allocated native error. The thrown
    reference points into the post-state and its prototype is 38. -/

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

open Typed.Invariant.Script.ErrorSteps
variable {n : Nat} {expr : E .t_ext_expr} {post : E .t_state}


def TypeErrorBox.message : E .t_value := F.undef_0

theorem TypeErrorBox.undefined : TypeErrorBox.message.val = Concrete.undef := by
  change op {} "value_prim" [op {} "undef" []] = _
  rw [compute_eq (xs:=[]) (v:=Concrete.undef) r1012 rfl rfl]
  exact compute_eq r1016 (single_ok (by simp [Concrete.undef,T.ok])) rfl

def TypeErrorBox.result (ok : StateOK st.val) (whereAt : Allocation st.val n) :=
  F.out_ter_2 (TypeErrorBox.after ok whereAt) (TypeErrorBox.pointer ok whereAt)

def TypeErrorBox.thrown (ok : StateOK st.val) (whereAt : Allocation st.val n) :=
  F.out_ter_2 (TypeErrorBox.after ok whereAt) (F.res_throw_1 (TypeErrorBox.pointer ok whereAt))

theorem TypeErrorBox.live (ok : StateOK st.val) (whereAt : Allocation st.val n) :
    Typed.Invariant.Value (TypeErrorBox.outHeap st n) (Total.Heap.address n) :=
  .object ((TypeErrorBox.written ok whereAt).2.1.symm ▸ (TypeErrorBox.fresh ok).live)

theorem TypeErrorBox.normal (ok : StateOK st.val) (whereAt : Allocation st.val n) :
    (TypeErrorBox.result ok whereAt).val =
      normalOut (TypeErrorBox.outHeap st n) (Total.Heap.address n) := by
  change op {} "out_ter" [TypeErrorBox.outHeap st n,op {} "res_normal"
    [op {} "resvalue_value" [op {} "value_object" [Total.Heap.address n]]]] = _
  rw [ptr_node (by simp [Total.Heap.address,loc,T.ok])]
  exact emit_value (TypeErrorBox.written ok whereAt).1 (TypeErrorBox.live ok whereAt)

theorem TypeErrorBox.abrupt (ok : StateOK st.val) (whereAt : Allocation st.val n) :
    (TypeErrorBox.thrown ok whereAt).val =
      done (TypeErrorBox.outHeap st n) (Concrete.result "throw" (Total.Heap.address n)) := by
  change op {} "out_ter" [TypeErrorBox.outHeap st n,op {} "res_throw"
    [op {} "resvalue_value" [op {} "value_object" [Total.Heap.address n]]]] = _
  rw [ptr_node (by simp [Total.Heap.address,loc,T.ok])]
  exact emit_throw (TypeErrorBox.written ok whereAt).1 (TypeErrorBox.live ok whereAt)

theorem TypeErrorBox.built (ok : StateOK st.val) (whereAt : Allocation st.val n) :
    Execution.Derives cfg (.expr st cx
      (F.spec_build_error_2 TypeErrorBox.proto TypeErrorBox.message)
      (TypeErrorBox.result ok whereAt)) :=
  .red_spec_build_error st cx TypeErrorBox.body TypeErrorBox.proto TypeErrorBox.message
    (TypeErrorBox.pointer ok whereAt) (TypeErrorBox.after ok whereAt) _ rfl
    (TypeErrorBox.link ok whereAt)
    (.red_spec_build_error_1_no_msg _ _ _ _ rfl)

theorem TypeErrorBox.raises (ok : StateOK st.val) (whereAt : Allocation st.val n) :
    Execution.Derives cfg (.expr st cx (F.spec_error_1 F.native_error_type_0)
      (TypeErrorBox.thrown ok whereAt)) :=
  .red_spec_error st cx _ _ _ (TypeErrorBox.built ok whereAt)
    (.red_spec_error_1 st (TypeErrorBox.after ok whereAt) cx (TypeErrorBox.pointer ok whereAt))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.TypeErrorBox.undefined
#print axioms JsProof.JSCert.Source.TypeErrorBox.live
#print axioms JsProof.JSCert.Source.TypeErrorBox.normal
#print axioms JsProof.JSCert.Source.TypeErrorBox.abrupt
#print axioms JsProof.JSCert.Source.TypeErrorBox.built
#print axioms JsProof.JSCert.Source.TypeErrorBox.raises
