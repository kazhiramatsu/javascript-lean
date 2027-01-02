import JSourcePreventDistinct

/-! Restore the lookup path after the write using the parent frame
    rule. The closed child can still invoke the same setter. -/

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

def Prevent.finish (valid : Text.Valid word) := Prevent.after (Prevent.row valid)

theorem Prevent.end_state (valid : Text.Valid word) :
    StateOK (Prevent.finish valid).val ∧
      Later (Prevent.start valid).val (Prevent.finish valid).val :=
  Prevent.state (Prevent.row valid) (Accessor.final valid Prevent.live).state

theorem Prevent.end_slot (valid : Text.Valid word) {j : Nat} (small : j < capacity) :
    getObj (Prevent.finish valid).val (loc j) = getObj initial (loc j) :=
  (Prevent.other (Prevent.row valid) (Accessor.final valid Prevent.live).state
    (address_not_initial small 2)).trans (Accessor.builtin valid Prevent.live small)

theorem Prevent.end_path (valid : Text.Valid word) :
    Inherited.Path (Prevent.finish valid) word (addressOf 65538) (some Prevent.setter) := by
  have state := (Accessor.final valid Prevent.live).state
  have parent := Prevent.frame (Prevent.row valid) state (Prevent.parent valid)
    (by simp [addressOf,loc])
  apply Inherited.Path.next (i:=65537)
  · exact Inherited.Layer.ordinary (Prevent.ready (Prevent.row valid)) rfl rfl
  · have head := Inherited.Layer.ordinary (word:=word) parent rfl rfl
    rw [Accessor.table,Object.own_put] at head
    exact .hit head

theorem Prevent.end_methods (valid : Text.Valid word) :
    Property.Methods (Prevent.finish valid) (addressOf 65538) := by
  have ready := Prevent.ready (Prevent.row valid)
  constructor <;> rw [Prevent.finish,ready.found] <;> rfl

theorem Prevent.after_test (valid : Text.Valid word) :
    Execution.Derives cfg (.expr (Prevent.finish valid) cx (Prevent.observe (addressOf 65538))
      out) ↔ out = F.out_ter_2 (Prevent.finish valid) F.false_0 := by
  apply Prevent.observe_iff (Prevent.ready (Prevent.row valid))
  change slot (getObj (Prevent.finish valid).val (loc 57)) "object_call_" = _
  rw [Prevent.end_slot valid (by decide)]
  exact Prevent.test_call

theorem Prevent.repeat_put (valid : Text.Valid word) (strict : Bool) :
    let s := Prevent.finish valid
    Execution.Derives cfg (.expr s cx (F.spec_object_put_4 (addressOf 65538) (HeapReplay.key valid)
      (F.value_object_1 (addressOf 65538)) (StringDefine.throwing strict)) out) ↔
      out = F.out_void_1 s := by
  intro s
  have field : slot (getObj s.val (loc 60)) "object_call_" =
      present (.node "call_prealloc" [loc 60]) := by
    rw [show getObj s.val (loc 60) = _ from Prevent.end_slot valid (j:=60) (by decide)]
    exact Prevent.block_call
  have twice := Prevent.twice (Prevent.row valid) (Accessor.final valid Prevent.live).state
  exact (Prevent.put (Prevent.ready (Prevent.row valid)) (Prevent.end_state valid).1
    (Prevent.end_path valid) (Prevent.end_methods valid) valid rfl
    (StringDefine.clean strict) field).trans (by rw [twice]; rfl)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Prevent.end_state
#print axioms JsProof.JSCert.Source.Prevent.end_slot
#print axioms JsProof.JSCert.Source.Prevent.end_path
#print axioms JsProof.JSCert.Source.Prevent.end_methods
#print axioms JsProof.JSCert.Source.Prevent.after_test
#print axioms JsProof.JSCert.Source.Prevent.repeat_put
