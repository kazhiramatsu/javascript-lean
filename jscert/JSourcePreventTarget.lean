import JSourcePreventSetter

/-! Construct a holder with a native setter and a child inheriting it.
    An isExtensible observation uses the Object constructor as receiver. -/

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
variable {g : Option Nat} {en co : Bool} {lhs rhs : E .t_expr}
  {entry middle : E .t_state} {k : Nat}

def Prevent.setter := Descriptor.accessor none (some 60) true true

theorem Prevent.live : LiveDescriptor initial Prevent.setter :=
  ⟨trivial,⟨initial_state.builtin (by decide),_,Prevent.block_call⟩⟩

def Prevent.start (valid : Text.Valid word) := Accessor.heap valid Prevent.live

theorem Prevent.row (valid : Text.Valid word) :
    HeapReplay.Ready (Prevent.start valid) (addressOf 65538) Accessor.child Accessor.label nilV :=
  Accessor.child_ready valid Prevent.live

theorem Prevent.parent (valid : Text.Valid word) :
    HeapReplay.Ready (Prevent.start valid) (addressOf 65537) (Accessor.table word Prevent.setter)
      Accessor.label nilV :=
  Accessor.holder_ready valid Prevent.live

theorem Prevent.initial_put (valid : Text.Valid word) :
    slot (getObj (Prevent.start valid).val (loc 60)) "object_call_" =
      present (.node "call_prealloc" [loc 60]) := by
  rw [Prevent.start,Accessor.builtin _ _ (by decide)]
  exact Prevent.block_call

theorem Prevent.initial_test (valid : Text.Valid word) :
    slot (getObj (Prevent.start valid).val (loc 57)) "object_call_" =
      present (.node "call_prealloc" [loc 57]) := by
  rw [Prevent.start,Accessor.builtin _ _ (by decide)]
  exact Prevent.test_call

def Prevent.observe (l : E .t_object_loc) :=
  F.spec_call_3 (addressOf 57) (F.value_object_1 (addressOf 49))
    (F.sym47 (F.value_object_1 l) F.nil_0)

theorem Prevent.observe_iff (r : HeapReplay.Ready st l o c m)
    (field : slot (getObj st.val (loc 57)) "object_call_" =
      present (.node "call_prealloc" [loc 57])) :
    Execution.Derives cfg (.expr st cx (Prevent.observe l) out) ↔
      out = F.out_ter_2 st (StringDefine.throwing o.extensible) :=
  Prevent.test_iff r (Accessor.receiver_ok (by simp [addressOf,loc,T.ok]))
    (by simp [addressOf,loc,T.ok]) field

theorem Prevent.before (valid : Text.Valid word) :
    Execution.Derives cfg (.expr (Prevent.start valid) cx
      (Prevent.observe (addressOf 65538)) out) ↔
      out = F.out_ter_2 (Prevent.start valid) F.true_0 :=
  Prevent.observe_iff (Prevent.row valid) (Prevent.initial_test valid)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Prevent.live
#print axioms JsProof.JSCert.Source.Prevent.row
#print axioms JsProof.JSCert.Source.Prevent.parent
#print axioms JsProof.JSCert.Source.Prevent.initial_put
#print axioms JsProof.JSCert.Source.Prevent.initial_test
#print axioms JsProof.JSCert.Source.Prevent.observe_iff
#print axioms JsProof.JSCert.Source.Prevent.before
