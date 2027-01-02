import JSourcePreventNative
import JSourcePushSelect

/-! An accessor can install Array.prototype.push as its getter.
    Preallocated dispatch recovers the actual receiver and empty argument list. -/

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

theorem Push.identifier : F.prealloc_array_proto_push_0.val = loc 5 :=
  (WithStmt.preset r387).trans rfl

theorem Push.layout :
    getObj initial (loc 5) = nativeFn (loc 5) false Prevent.base := by rfl

theorem Push.method :
    slot (getObj initial (loc 5)) "object_call_" = present (.node "call_prealloc" [loc 5]) := by
  have keyed : Keyed Prevent.base := keyed_builtin _ _ _ (by decide +kernel)
  rw [Push.layout]
  exact (keyed.native_call _ _).2

theorem Push.native :
    Execution.Derives cfg (.expr st cx (F.spec_call_prealloc_3
      F.prealloc_array_proto_push_0 (WithStmt.boxed n) F.nil_0) out) ↔
    Execution.Derives cfg (.expr st cx (F.spec_call_array_proto_push_1_2
      (F.out_ter_2 st (WithStmt.pointer n)) F.nil_0) out) := by
  refine ⟨?_,fun next => .red_spec_call_array_proto_push _ _ _ _ _ _
    (.red_spec_to_object_object _ _ _) next⟩
  intro ran
  have clean : (WithStmt.boxed n).val.ok = true := by
    rw [WithStmt.boxed_value]
    exact WithStmt.pointer_clean _
  have code := Accessor.raw_builtin_args (argv:=F.nil_0) Accessor.empty_clean Push.identifier clean
  generalize F.spec_call_prealloc_3 F.prealloc_array_proto_push_0
    (WithStmt.boxed n) F.nil_0 = call at ran code
  have selected : Preallocated.Call cfg .prealloc_array_proto_push (.expr st cx call out) :=
    Preallocated.select ran code
  cases selected with
  | red_spec_call_array_proto_push _ _ this args _ reply body next =>
    obtain ⟨_,input,params⟩ := triple (unwrap r655 code).2
    have fixed : reply = F.out_ter_2 st (WithStmt.pointer n) := by
      refine WithStmt.convert_only body ?_
      change op {} "spec_to_object" [this.val] = _
      rw [input,WithStmt.boxed_value]
      exact node_eq r894 (single_ok (WithStmt.pointer_clean _))
    rw [fixed,show args = F.nil_0 from Subtype.ext params] at next
    exact next

theorem Push.invoke (ok : StateOK st.val) (ptr : addr.val.ok = true)
    (field : slot (getObj st.val addr.val) "object_call_" =
      present (.node "call_prealloc" [loc 5])) :
    Execution.Derives cfg (.expr st cx (F.spec_call_3 addr (WithStmt.boxed n) F.nil_0) out) ↔
    Execution.Derives cfg (.expr st cx (F.spec_call_array_proto_push_1_2
      (F.out_ter_2 st (WithStmt.pointer n)) F.nil_0) out) := by
  rw [← Push.identifier] at field
  have good : F.prealloc_array_proto_push_0.val.ok = true := by
    rw [Push.identifier]; simp [loc,T.ok]
  have clean : (WithStmt.boxed n).val.ok = true := by
    rw [WithStmt.boxed_value]
    exact WithStmt.pointer_clean _
  exact (Accessor.builtin_call ok.clean ptr clean good field).trans Push.native

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.identifier
#print axioms JsProof.JSCert.Source.Push.layout
#print axioms JsProof.JSCert.Source.Push.method
#print axioms JsProof.JSCert.Source.Push.native
#print axioms JsProof.JSCert.Source.Push.invoke
