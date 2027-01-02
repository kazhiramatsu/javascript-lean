import JSourcePushRepeatModern

/-! For each completed prefix observe the length, the saved result and whether the initial heap was changed. -/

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

def Push.expectedLength : Nat → Option Descriptor
  | 0 => none
  | _+1 => some (.fresh Push.zeroValue)

theorem Push.modern_fields_at (k : Nat) :
    let h := Push.modernState k
    (h.node Push.childId).bind (fun o => o.own Objects.Assign.lengthKey) = Push.expectedLength k ∧
    h.node Push.holderId = Push.graph.node Push.holderId ∧
    (h = Push.graph ↔ k = 0) := by
  cases k with
  | zero => exact ⟨Push.modern_fields.1,rfl,iff_of_true rfl rfl⟩
  | succ n =>
    obtain ⟨_,found,same,diff⟩ := Push.modern_fields
    exact ⟨found,same,iff_of_false diff (Nat.succ_ne_zero n)⟩

theorem Push.fields_at (valid : Text.Valid word) (apart : StringBox.name ≠ word) (k : Nat) :
    let h := Push.loopState valid k
    Property.readOwn h.val (Heap.address 2) Objects.Assign.lengthKey = Push.expectedLength k ∧
    getObj h.val (loc 65537) = getObj (Push.beforeGet valid).val (loc 65537) ∧
    (h = Push.beforeGet valid ↔ k = 0) := by
  cases k with
  | zero =>
    refine ⟨?_,rfl,iff_of_true rfl rfl⟩
    have original := Accessor.child_ready valid Push.getter_live
    unfold Property.readOwn
    change (match (getObj (Accessor.heap valid Push.getter_live).val (addressOf 65538).val).atN 0 with
      | .obj o => o.own Objects.Assign.lengthKey
      | _ => none) = none
    rw [original.found]
    rfl
  | succ n =>
    obtain ⟨_,found,same,diff⟩ := Push.getter_frame valid apart {} Property.caller
    exact ⟨found,same,iff_of_false diff (Nat.succ_ne_zero n)⟩

theorem Push.after_turns (valid : Text.Representable word) (apart : StringBox.name ≠ word)
    (cfg : Input) (strict dot : Bool) (k : Nat) (t : E .t_state) (rv : Switch.Saved) :
    Spin.Prefix cfg (Receiver.context 65538 strict) ForLoop.Reference.labels F.None_0 F.None_0
      (Receiver.command valid.1 dot) k (Push.beforeGet valid.1) F.resvalue_empty_0 t rv ↔
      t = Push.loopState valid.1 k ∧ rv = Push.loopValue k := by
  have path := (Push.loop_trace valid apart cfg strict dot).take k
  exact ⟨fun h => h.unique path, by rintro ⟨rfl,rfl⟩; exact path⟩

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.modern_fields_at
#print axioms JsProof.JSCert.Source.Push.fields_at
#print axioms JsProof.JSCert.Source.Push.after_turns
