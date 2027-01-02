import JSourceSetterResult
import JSourceReceiverApply

/-! Two native methods accept the setter argument. The valueOf method
    returns the receiver and the strict thrower allocates a fresh error. -/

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

variable {raised reply : E .t_out} {expr : E .t_ext_expr}
  {item : E .t_value} {returned : Objects.Value} {b : E .t_bool}
  {g : Option Nat} {en co : Bool} {n : Nat}

theorem Setter.argument (value : x.val.ok = true) :
    (F.sym47 x F.nil_0).val.ok = true :=
  (total_sym47 x F.nil_0 value Accessor.empty_clean).2

theorem Setter.identity_call (safe : st.val.ok = true) (value : x.val.ok = true)
    (field : slot (getObj st.val (loc i)) "object_call_" =
      Concrete.present (.node "call_prealloc" [loc 66])) :
    Setter.Call cfg st cx i (WithStmt.pointer n) x out ↔
      out = F.out_ter_2 st (WithStmt.pointer n) := by
  rw [← Accessor.value_identity] at field
  have good : F.prealloc_object_proto_value_of_0.val.ok = true := by
    rw [Accessor.value_identity]; simp [loc,T.ok]
  have input : (WithStmt.boxed n).val.ok = true := by
    rw [WithStmt.boxed_value]
    exact WithStmt.pointer_clean _
  exact (Accessor.builtin_call_args (Setter.argument value) safe
    (fn:=addressOf i) (by simp [addressOf,loc,T.ok]) input good field).trans
    (Accessor.value_of_args (Setter.argument value))

theorem Setter.throw_call (ok : StateOK st.val) (alloc : Allocation st.val n)
    (ptr : l.val.ok = true) (value : x.val.ok = true)
    (field : slot (getObj st.val (loc i)) "object_call_" =
      Concrete.present (.node "call_prealloc" [loc 73])) :
    Setter.Call cfg st cx i l x out ↔ out = TypeErrorBox.thrown ok alloc := by
  rw [← thrower_identity] at field
  have good : F.prealloc_throw_type_error_0.val.ok = true := by
    rw [thrower_identity]; simp [loc,T.ok]
  have receiver := Accessor.receiver_ok ptr
  exact (Accessor.builtin_call_args (Setter.argument value) ok.clean
    (fn:=addressOf i) (by simp [addressOf,loc,T.ok]) receiver good field).trans
    ((Accessor.thrower_args (Setter.argument value) receiver).trans (TypeErrorBox.iff ok alloc))

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Setter.argument
#print axioms JsProof.JSCert.Source.Setter.identity_call
#print axioms JsProof.JSCert.Source.Setter.throw_call
