import JSourcePushScript

/-! The parsed script, the pinned method call and the JSCert builtin retain precisely the same length and the missing first element. -/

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
set_option exponentiation.threshold 4096

theorem Push.executed (freeze : Bool) (last : EditScripts.Realm) :
    EditScripts.Sequence EditScripts.initial (Push.program freeze) last ↔
      last = Push.base freeze := by
  have run : EditScripts.execute EditScripts.initial (Push.program freeze) =
      some (Push.base freeze) := by cases freeze <;> rfl
  rw [← EditScripts.execute_iff,run,Option.some.injEq,eq_comm]

theorem Push.source_agreement (freeze strict : Bool) (last : EditScripts.Realm) :
    let changed := TypeErrorBox.outHeap (Push.locked .posZero) 3
    EditScripts.Pass strict (script strict (Push.source freeze)) ∧
    (EditScripts.Sequence EditScripts.initial (Push.program freeze) last ↔
      last = Push.base freeze) ∧
    EditScripts.Invoked (Push.base freeze) Push.methodCall (.typeError,Push.base freeze) ∧
    (Execution.Derives cfg (.expr (Push.locked .posZero) cx
      (F.spec_call_3 (addressOf 5) (WithStmt.boxed 1) F.nil_0) out) ↔
        out.val = done changed (Concrete.result "throw" (Heap.address 3))) ∧
    getObj changed (Heap.address 3) = TypeErrorBox.raw ∧
    (Push.size.eval (Push.base freeze) = some (.primitive (.number .posZero),Push.base freeze) ∧
      Property.readOwn changed (Heap.address 1) Objects.Assign.lengthKey = some (Push.fixed .posZero)) ∧
    (Push.first.eval (Push.base freeze) = some (.primitive (.flag true),Push.base freeze) ∧
      Property.readOwn changed (Heap.address 1) (Objects.Assign.indexKey 0) = none) :=
  ⟨Push.passes freeze strict,Push.executed freeze last,Push.pinned_failed freeze,
    (Push.agreement (cfg := cfg) (cx := cx) (out := out) freeze (.typeError,Push.base freeze)).2⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.executed
#print axioms JsProof.JSCert.Source.Push.source_agreement
