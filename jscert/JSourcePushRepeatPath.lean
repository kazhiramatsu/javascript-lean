import JSourceForSpinExamples
import JSourcePushEffectWritable

/-! The new length property leaves the independent getter lookup on the prototype intact. -/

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

def Push.lengthChild := Accessor.child.put Objects.Assign.lengthKey (.fresh Push.zeroValue)

theorem Push.written_child (valid : Text.Valid word) :
    HeapReplay.Ready (Push.afterGet valid) (WithStmt.pointer 2)
      Push.lengthChild Accessor.label nilV :=
  (Accessor.child_ready valid Push.getter_live).afterPut StringBox.name_valid
    (.fresh Push.zeroValue)

theorem Push.written_parent (valid : Text.Valid word) (apart : StringBox.name ≠ word) :
    HeapReplay.Ready (Push.afterGet valid) (addressOf 65537)
      (Accessor.table word Push.getter) Accessor.label nilV := by
  have ready := Push.written_child valid
  have parent := Accessor.holder_ready valid Push.getter_live
  have frame := Push.getter_frame valid apart {} Property.caller
  exact ⟨ready.state,ready.atHeap,parent.pointer,frame.2.2.1.trans parent.found,parent.valid⟩

theorem Push.retained (valid : Text.Valid word) (apart : StringBox.name ≠ word) :
    Inherited.Path (Push.afterGet valid) word (addressOf 65538) (some Push.getter) := by
  have miss := Inherited.Layer.ordinary (word:=word) (Push.written_child valid) rfl rfl
  have ne : Key.string word ≠ Objects.Assign.lengthKey := by
    intro same
    exact apart (Key.string.inj same).symm
  rw [Push.lengthChild,Object.own_put_other _ ne] at miss
  apply Inherited.Path.next (i:=65537) miss
  have found := Inherited.Layer.ordinary (word:=word) (Push.written_parent valid apart) rfl rfl
  rw [Accessor.table,Object.own_put] at found
  exact .hit found

theorem Push.written_slots (valid : Text.Valid word) :
    Property.Readable (Push.afterGet valid) (WithStmt.pointer 2) := by
  have heap := Push.written_child valid
  constructor
  · rw [heap.found]; rfl
  · rw [heap.found]; rfl
  · unfold OrdinaryHas
    rw [heap.found]
    rfl

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.written_child
#print axioms JsProof.JSCert.Source.Push.written_parent
#print axioms JsProof.JSCert.Source.Push.retained
#print axioms JsProof.JSCert.Source.Push.written_slots
