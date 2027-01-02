import JSourcePushRepeatPath

/-! After the first read, the next push must rewrite the same own writable zero. -/

set_option backward.match.sparseCases false
set_option maxHeartbeats 4000000
set_option maxRecDepth 17000
set_option Elab.async false

set_option autoImplicit false
set_option exponentiation.threshold 2048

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

open Typed.Invariant.Script
open Typed.Invariant.Script.PushSteps
open Switch (Exact)

def Push.positiveZero : E .t_prim := ⟨num .posZero,(Primitive.number _).typed⟩

theorem Push.repeated_body (valid : Text.Valid word) (apart : StringBox.name ≠ word) :
    Execution.Derives cfg (.expr (Push.afterGet valid) cx
      (F.spec_call_3 (Binder.address 5) (F.value_object_1 (addressOf 65538)) F.nil_0) out) ↔
      out.val = normalOut (Push.afterGet valid).val (num .posZero) := by
  have frame := (Push.getter_frame valid apart cfg cx).1
  have normal : Property.Ordinary Push.lengthChild Accessor.label nilV := by constructor <;> rfl
  have found : Push.lengthChild.own Objects.Assign.lengthKey = some (.fresh Push.zeroValue) :=
    Object.own_put _ _ _
  have field : slot (getObj (Push.afterGet valid).val (loc 5)) "object_call_" =
      Concrete.present (.node "call_prealloc" [loc 5]) := by
    rw [frame.elsewhere _ (by intro h; cases h),
      Push.beforeGet,Accessor.builtin _ _ (by decide)]
    exact Push.method
  have result := Push.writable (addr:=Binder.address 5) (p:=Push.positiveZero)
    (d:=.number .posZero) (en:=true) (co:=true) normal (Push.written_child valid)
    frame.state (Push.written_slots valid) found rfl (by change (loc 5).ok = true; simp [loc,T.ok])
    field cfg cx
  have same := result.2.2.1.mpr rfl
  have exactCall := result.2.2.2 out
  rw [same] at exactCall
  exact exactCall

theorem Push.repeated_read (valid : Text.Valid word) (apart : StringBox.name ≠ word) :
    Execution.Derives cfg (.expr (Push.afterGet valid) cx
      (F.spec_object_get_2 (addressOf 65538) (HeapReplay.key valid)) out) ↔
      out.val = normalOut (Push.afterGet valid).val (num .posZero) := by
  exact (Accessor.call (i:=5) (Push.retained valid apart) valid rfl
    (Push.written_slots valid).get).trans (Push.repeated_body valid apart)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.repeated_body
#print axioms JsProof.JSCert.Source.Push.repeated_read
