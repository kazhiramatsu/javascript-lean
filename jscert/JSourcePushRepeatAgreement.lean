import JSourcePushRepeatObservation

/-! An independent getter trace and a prefix of the corrected for loop give the same projected observations. -/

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

open Typed.Invariant.Script
open Typed.Invariant.Script.PushSteps
open Switch (Exact)
open JsProof.Test262
set_option exponentiation.threshold 4096

def Push.SameObservation (s : E .t_state) (h : EditScripts.Realm) : Prop :=
  Property.readOwn s.val (Heap.address 2) Objects.Assign.lengthKey =
    (h.node Push.childId).bind (fun o => o.own Objects.Assign.lengthKey) ∧
  (s = Push.beforeGet Push.x_valid.1 ↔ h = Push.graph) ∧
  getObj s.val (loc 65537) = getObj (Push.beforeGet Push.x_valid.1).val (loc 65537) ∧
  h.node Push.holderId = Push.graph.node Push.holderId

theorem Push.canonical (k : Nat) :
    Push.SameObservation (Push.loopState Push.x_valid.1 k) (Push.modernState k) := by
  obtain ⟨legacy,held,original⟩ := Push.fields_at Push.x_valid.1 Push.x_apart k
  obtain ⟨modern,same,unchanged⟩ := Push.modern_fields_at k
  exact ⟨legacy.trans modern.symm,original.trans unchanged.symm,held,same⟩

theorem Push.trace_agreement (cfg : Input) (strict dot : Bool)
    (other : Objects.Calls EditScripts.State)
    {states : Nat → EditScripts.Realm} {values : Nat → Objects.Completion Objects.Value}
    (right : Push.ModernTrace other states values)
    {stores : Nat → E .t_state} {saved : Nat → Switch.Saved}
    (start : stores 0 = Push.beforeGet Push.x_valid.1) (empty : saved 0 = F.resvalue_empty_0)
    (left : Spin.Trace cfg (Receiver.context 65538 strict) ForLoop.Reference.labels
      F.None_0 F.None_0 (Receiver.command Push.x_valid.1 dot) stores saved) (k : Nat) :
    Push.SameObservation (stores k) (states k) ∧
    values k = .normal Push.zeroValue ∧ (saved (k+1)).val = .val Push.zeroValue ∧
    (stores (k+1) = stores k ↔ states (k+1) = states k) ∧
    (states (k+1) = states k ↔ k ≠ 0) := by
  obtain ⟨rfl,rfl⟩ := (Push.modern_trace_iff other states values).mp right
  obtain ⟨rfl,rfl⟩ := left.unique (Push.loop_trace Push.x_valid Push.x_apart cfg strict dot) start empty
  refine ⟨Push.canonical k,rfl,rfl,?_,?_⟩
  · cases k with
    | zero => exact (Push.canonical 1).2.1
    | succ => exact iff_of_true rfl rfl
  · cases k with
    | zero => exact iff_of_false Push.modern_fields.2.2.2 (fun h => h rfl)
    | succ k => exact iff_of_true rfl (Nat.succ_ne_zero k)

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.canonical
#print axioms JsProof.JSCert.Source.Push.trace_agreement
