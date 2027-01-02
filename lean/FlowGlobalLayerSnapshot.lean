import FlowGlobalLayerCells
import FlowIntrinsicSnapshot
import FlowClassLinearClosed

/-!
The lexical Array cell and the global Array property are distinct
reads. Check the callable object and snapshot the own descriptor
without calling its value. Keep the fresh descriptor heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.GlobalLayerComposition
open Flow.Linear
open AnnexEvalComposition (Trace bind_iff then_iff done_iff)
open Objects (Object Key ObjectId Heap)
open Objects.TopLevel (Env find)
open Directive (key number)
open GlobalLayer (V Body room pending installed entry beforeA afterA beforeB afterB beforeC finish a b c)
variable {e t u : Env} {k : Key} {v : V} {w strict nested : Bool} {mode : Option Bool}
  {act : Body} {p : Script} {h g : Store}

open GlobalLayer (initial realm arrayKey other arrayHeap Callable EachRead)
open EvalBaseComposition (fresh)
variable {i : ObjectId}

def read (i : ObjectId) (k : Key) : Code Store V := closed (IntrinsicPlans.read i k)

theorem read_iff : Trace (read i k) h v g ↔ IntrinsicOwn.Reads h i k v ∧ h = g :=
  Flow.VM.execution_iff.trans (closed_iff.trans (IntrinsicPlans.read_iff (sys:=IntrinsicPlans.system)))

def snapshot : Code Store ObjectId := closed (IntrinsicPlans.snapshot 2 0 arrayKey)

theorem snapshot_iff : Trace snapshot h i g ↔
    IntrinsicOwn.getOwnDescriptor h 2 0 arrayKey = some (.normal (.object i),g) :=
  Flow.VM.execution_iff.trans (closed_iff.trans (IntrinsicPlans.snapshot_iff (sys:=IntrinsicPlans.system)))

def callable (i : ObjectId) : Code Store Unit := .read fun h =>
  require (Properties.intrinsicArity "Array" = some 1 ∧ h.node i = some (GeneratorMeta.fn 1 "Array" 1))
    (.done ())

theorem callable_ok (ok : Callable h i) : store (callable i) h = some h := by
  rw [callable,store_read,GlobalTopComposition.finished]
  exact ⟨ok,rfl⟩

def inspect (strict : Bool) : Code Store ObjectId :=
  (fresh (GeneratorMeta.fn 1 "Array" 1)).bind fun _ =>
    match (Objects.TopLevel.Goal.script strict).thisValue 2 with
    | .object idx => (read idx arrayKey).bind fun
      | .object fn => (callable fn).bind fun _ => snapshot
      | _ => .blocked "Array is not a function"
    | _ => .blocked "expected a script receiver"

theorem inspect_ok (strict : Bool) (fn : Callable arrayHeap 3)
    (entry : IntrinsicOwn.Reads arrayHeap 2 arrayKey (.object 3))
    (seen : IntrinsicOwn.getOwnDescriptor arrayHeap 2 0 arrayKey =
      some (.normal (.object i),g)) :
    Trace (inspect strict) (initial realm.target) i g := by
  have made : Trace (fresh (GeneratorMeta.fn 1 "Array" 1))
      (initial realm.target) 3 arrayHeap := trace_iff.mpr rfl
  refine bind_iff.mpr ⟨_,_,made,?_⟩
  change Trace ((read 2 arrayKey).bind _) _ _ _
  refine bind_iff.mpr ⟨_,_,read_iff.mpr ⟨entry,rfl⟩,?_⟩
  exact then_iff.mpr ⟨_,store_trace.mpr (callable_ok fn),snapshot_iff.mpr seen⟩

def assertField (i : ObjectId) (name : String) (expected : Bool) : Code Store Unit :=
  (read i (key name)).bind fun seen => require (seen = .primitive (.flag expected)) (.done ())

theorem field_ok {name expected}
    (ok : IntrinsicOwn.Reads h i (key name) (.primitive (.flag expected))) :
    store (assertField i name expected) h = some h := by
  rw [assertField,store_continue (trace_iff.mp (read_iff.mpr ⟨ok,rfl⟩)),require,ite_eq_left rfl];rfl

def fields (i : ObjectId) : Code Store Unit :=
  (assertField i "configurable" true).bind fun _ =>
    (assertField i "enumerable" false).bind fun _ => assertField i "writable" true

theorem fields_ok (ok : EachRead h i) :
    store (fields i) h = some h := by
  rw [fields,store_prefix (field_ok ok.1),store_prefix (field_ok ok.2.1),field_ok ok.2.2]

end JsProof.Test262.GlobalLayerComposition
