import JSourcePushGetterBlock
import JSourcePushEffectAgreement

/-! Run the same two reads with the Test262 ArrayUpdate implementation and its installed push intrinsic. Every unmodeled call handler is quantified. -/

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

def Push.xKey : Text := [120]

def Push.holderId := EditScripts.initial.nodes.length
def Push.childId := Push.holderId + 1

def Push.installedGetter : Descriptor :=
  .accessor (some (EditScripts.slot (.ends .push))) none true true

def Push.holderObject : Object :=
  ({ prototype := some 0 } : Object).put (.string Push.xKey) Push.installedGetter

def Push.instance : Object := { prototype := some Push.holderId }

def Push.graph : EditScripts.Realm :=
  let h := (EditScripts.initial.allocate Push.holderObject).2
  (h.allocate Push.instance).2

def Push.written : EditScripts.Realm :=
  Push.graph.setNode Push.childId
    (Push.instance.put Objects.Assign.lengthKey (.fresh Push.zeroValue))

def Push.request : Objects.ArrayUpdate.Request :=
  ⟨.ends .push,.object Push.childId,[]⟩

def Push.editAnswer : Objects.Outcome EditScripts.State Objects.Value :=
  (.normal Push.zeroValue,Push.written)

theorem Push.modern_call :
    Objects.ArrayUpdate.invoke EditScripts.ops Push.graph Push.request EditScripts.budget =
      some Push.editAnswer := by rfl

theorem Push.modern_steps :
    ∃ n, Objects.ArrayUpdate.Executes EditScripts.ops Push.graph Push.request Push.editAnswer n ∧
      n ≤ EditScripts.budget :=
  Objects.ArrayUpdate.invoke_iff.mp Push.modern_call

def Push.instrument (otherwise : Objects.Calls EditScripts.State) : Objects.Calls EditScripts.State :=
  fun id this args h =>
    if id = EditScripts.slot (.ends .push) then
      (Objects.ArrayUpdate.invoke EditScripts.ops h ⟨.ends .push,this,args⟩ EditScripts.budget).getD
        (otherwise id this args h)
    else otherwise id this args h

theorem Push.modern_path :
    Objects.Search Push.graph Push.childId (.string Push.xKey) 2
      (some ⟨Push.holderId,Push.installedGetter⟩) :=
  .parent (o := Push.instance) rfl rfl rfl
    (.own (o := Push.holderObject) rfl (Object.own_put _ _ _))

theorem Push.modern_get (otherwise : Objects.Calls EditScripts.State) :
    Objects.Get (Push.instrument otherwise) Push.graph Push.childId (.string Push.xKey)
      (.object Push.childId) 2 Push.editAnswer := by
  have action : Push.instrument otherwise (EditScripts.slot (.ends .push))
      (.object Push.childId) [] Push.graph = Push.editAnswer := by
    unfold Push.instrument
    rw [ite_eq_left rfl]
    change (Objects.ArrayUpdate.invoke EditScripts.ops Push.graph Push.request
      EditScripts.budget).getD _ = _
    rw [Push.modern_call]
    rfl
  refine ⟨_,Push.modern_path,?_⟩
  rw [← action]
  exact .getter

theorem Push.modern_follow (otherwise : Objects.Calls EditScripts.State) :
    Objects.Get otherwise Push.written Push.childId Objects.Assign.lengthKey
      (.object Push.childId) 1 Push.editAnswer := by
  apply Objects.get_iff.mpr
  rfl

theorem Push.modern_fields :
    (Push.graph.node Push.childId).bind (fun o => o.own Objects.Assign.lengthKey) = none ∧
    (Push.written.node Push.childId).bind (fun o => o.own Objects.Assign.lengthKey) =
      some (.fresh Push.zeroValue) ∧
    Push.written.node Push.holderId = Push.graph.node Push.holderId ∧
    Push.written ≠ Push.graph := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro eq
  have a : (Push.written.node Push.childId).bind (fun o => o.own Objects.Assign.lengthKey) =
      some (.fresh Push.zeroValue) := rfl
  rw [eq] at a
  change none = some _ at a
  cases a

end JsProof.JSCert.Source

#print axioms JsProof.JSCert.Source.Push.modern_call
#print axioms JsProof.JSCert.Source.Push.modern_steps
#print axioms JsProof.JSCert.Source.Push.modern_path
#print axioms JsProof.JSCert.Source.Push.modern_get
#print axioms JsProof.JSCert.Source.Push.modern_follow
#print axioms JsProof.JSCert.Source.Push.modern_fields
