import JSourceSetterChain
import JSourcePreventSelect
import JPreservationLocalEvalText
import JSiteData

/-! The two Object statics have arity one. Recover the native
    implementation from the initial heap and recover its actual argument. -/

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

open Typed.Invariant.Script.PreventSteps
variable {o : Object} {c m : T} {n j : Nat} {addr : E .t_object_loc}
  {expr : E .t_ext_expr} {a : E .t_object} {this arg : E .t_value}
  {b : E .t_bool} {argv : E (.seq .t_value)}

def Prevent.base :=
  Concrete.builtin (pre "prealloc_function_proto") (text "Function") [("length",num (.ofNat 1),false)]

theorem Prevent.block_id : F.prealloc_object_prevent_extensions_0.val = loc 60 :=
  (WithStmt.preset r420).trans rfl

theorem Prevent.test_id : F.prealloc_object_is_extensible_0.val = loc 57 :=
  (WithStmt.preset r417).trans rfl

theorem Prevent.block_layout :
    getObj initial (loc 60) = nativeFn (loc 60) false Prevent.base := by rfl

theorem Prevent.test_layout :
    getObj initial (loc 57) = nativeFn (loc 57) false Prevent.base := by rfl

theorem Prevent.block_call :
    slot (getObj initial (loc 60)) "object_call_" = present (.node "call_prealloc" [loc 60]) := by
  have keyed : Keyed Prevent.base := keyed_builtin _ _ _ (by decide +kernel)
  rw [Prevent.block_layout]
  exact (keyed.native_call _ _).2

theorem Prevent.test_call :
    slot (getObj initial (loc 57)) "object_call_" = present (.node "call_prealloc" [loc 57]) := by
  have keyed : Keyed Prevent.base := keyed_builtin _ _ _ (by decide +kernel)
  rw [Prevent.test_layout]
  exact (keyed.native_call _ _).2

theorem Prevent.one_arg (clean : x.val.ok = true) :
    (F.sym47 x F.nil_0).val = ls [x.val] := by
  change op {} "::" [x.val,(@F.nil_0 .t_value).val] = _
  rw [Accessor.empty_args]
  exact compute_eq r47 (both_ok clean (atom_clean _)) rfl

theorem Prevent.first (clean : x.val.ok = true) :
    holds (F.arguments_from_2 (F.sym47 x F.nil_0) (F.sym47 arg F.nil_0)) ↔ arg = x := by
  rw [Local.first_arg (Setter.argument clean) (Prevent.one_arg clean)]
  exact ⟨Subtype.ext,fun eq => congrArg Subtype.val eq⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Prevent.block_id
#print axioms JsProof.JSCert.Source.Prevent.test_id
#print axioms JsProof.JSCert.Source.Prevent.block_layout
#print axioms JsProof.JSCert.Source.Prevent.test_layout
#print axioms JsProof.JSCert.Source.Prevent.block_call
#print axioms JsProof.JSCert.Source.Prevent.test_call
#print axioms JsProof.JSCert.Source.Prevent.one_arg
#print axioms JsProof.JSCert.Source.Prevent.first
