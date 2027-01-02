import JSourcePushEdit
import JPreservationPropertyFrame

/-! The two operational judgments agree on failure, index absence and the length value. Only the JSCert receipt contains an explicit fresh error address. -/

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


open JsProof.Test262

theorem Push.outcome (size : Number) :
    (Push.failure size).val = done (TypeErrorBox.outHeap (Push.locked size) 3)
      (Concrete.result "throw" (Heap.address 3)) :=
  TypeErrorBox.abrupt (Push.prepared size).state (Push.prepared size).alloc

theorem Push.frame (size : Number) :
    let after := TypeErrorBox.outHeap (Push.locked size) 3
    getObj after (Heap.address 3) = TypeErrorBox.raw ∧
    (∀ k, k ≠ Heap.address 3 → getObj after k = getObj (Push.locked size).val k) ∧
    Property.readOwn after (Heap.address 1) Objects.Assign.lengthKey = some (Push.fixed size) ∧
    Property.readOwn after (Heap.address 1) (Objects.Assign.indexKey 0) = none := by
  have made := TypeErrorBox.written (st := Push.locked size)
    (Push.prepared size).state (Push.prepared size).alloc
  intro after
  have keep : getObj after (Heap.address 1) =
      getObj (Push.locked size).val (Heap.address 1) := made.2.2.1 _ (by change Heap.address 1 ≠ Heap.address 3; intro eq; cases eq)
  refine ⟨made.2.1,made.2.2.1,?_⟩
  have prior : getObj (Push.locked size).val (Heap.address 1) =
      record (Accessor.table StringBox.name (Push.fixed size)) Accessor.label nilV :=
    (Push.ready size).found
  unfold Property.readOwn
  rw [keep,prior]
  constructor <;> rfl

theorem Push.agreement (freeze : Bool) (res : Objects.Outcome EditScripts.State Objects.Value) :
    let h := Push.base freeze
    let o := TypeErrorBox.outHeap (Push.locked .posZero) 3
    (EditScripts.Invoked h Push.methodCall res ↔ res = (.typeError,h)) ∧
    (Execution.Derives cfg (.expr (Push.locked .posZero) cx
      (F.spec_call_3 (addressOf 5) (WithStmt.boxed 1) F.nil_0) out) ↔
        out.val = done o (Concrete.result "throw" (Heap.address 3))) ∧
    getObj o (Heap.address 3) = TypeErrorBox.raw ∧
    (Push.size.eval h = some (.primitive (.number .posZero),h) ∧
      Property.readOwn o (Heap.address 1) Objects.Assign.lengthKey = some (Push.fixed .posZero)) ∧
    (Push.first.eval h = some (.primitive (.flag true),h) ∧
      Property.readOwn o (Heap.address 1) (Objects.Assign.indexKey 0) = none) := by
  intro h o
  have pinned := Push.pinned_failed freeze
  have heap := Push.frame .posZero
  have edit := Push.pinned_frame freeze
  refine ⟨⟨fun actual => actual.deterministic pinned,fun eq => eq.symm ▸ pinned⟩,
    ?_,heap.1,⟨edit.2,heap.2.2.1⟩,edit.1,heap.2.2.2⟩
  rw [Push.locked_call]
  exact ⟨fun eq => eq.symm ▸ Push.outcome .posZero,
    fun eq => Subtype.ext (eq.trans (Push.outcome .posZero).symm)⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.outcome
#print axioms JsProof.JSCert.Source.Push.frame
#print axioms JsProof.JSCert.Source.Push.agreement
