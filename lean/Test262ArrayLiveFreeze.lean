import Test262ArrayLiveRead

/-!
Freezing Array.prototype.forEach affects the active method object.
It leaves the array and the property pointing to the method intact.
A subsequent freeze observes the same protected descriptors.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayLive
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text datum Reader)
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open IteratorCells (State Memory plain literal realm)
open IteratorCells.Read (binding)
open IteratorCells.Id (root source global mapFn control expected repeated)
open ArrayCallback (Method Invocation Trail)
open Assign (lengthKey indexKey)
open Iteration
open Assignments (ascii)

open ArrayThis (methodName methodId variableSlot)
open IteratorCells.Id (arrayProto arrayCtor)
open ArrayThis.Read (bool eq3 header returned initBool method)
open ArrayPrepare.Read (small assertTrue)
open IteratorCells.Read (value elements)
open IteratorMutate (setValue assigned)
open ArrayThis (checkedField checked_get)
open ArrayPrepare (installed available functionProto callId)
open ArrayPrepare.Read (returning)
open IteratorCells.Read (declaration)
open ArrayOrder.Read (post)
open ArrayDelete.Read (location cbHeader)
open ArrayOrder (Monitor)

def callable (m : Method) : Object :=
  { prototype := some functionProto
    properties := [(lengthKey,.data (num 1) false false true),
      (key "name",.data (str (methodName m)) false false true)] }

def freeze (h : Memory) : Option Memory := do
  guard (checkedField h arrayCtor (key "prototype") (.object arrayProto))
  guard (available .forEach h arrayProto)
  let (.normal true,t) ← Integrity.run Integrity.ordinary h methodId (.set .frozen) | none
  return t

variable {h t : Memory} {o : Object}

theorem fn_unique (m : Method) : (callable m).Unique := by
  change [lengthKey,key "name"].Nodup
  decide

theorem freeze_run (ok : freeze h = some t) :
    Get IteratorCells.invoke h arrayCtor (key "prototype") (.object arrayCtor)
      h.nodes.length (.normal (.object arrayProto),h) ∧
    Get IteratorCells.invoke h arrayProto (key "forEach") (.object arrayProto)
      h.nodes.length (.normal (.object methodId),h) ∧
    Integrity.Runs Integrity.ordinary h methodId (.set .frozen) (.normal true,t) ∧
    Integrity.apply Integrity.ordinary h (.object methodId) (.set .frozen) =
      some (.normal (.object methodId),t) := by
  obtain ⟨_,proto,rest⟩ := unpack ok
  obtain ⟨_,method,rest⟩ := unpack rest
  obtain ⟨⟨status,_⟩,ran,done⟩ := unpack rest
  refine ⟨checked_get (guarded proto),ArrayPrepare.installed_get (guarded method),?_⟩
  cases status with
  | normal yes =>
    cases yes <;> cases done
    exact ⟨Integrity.run_iff.mp ran,by rw [Integrity.apply,ran];rfl⟩
  | _ => cases done

theorem active (ok : freeze h = some t) (present : h.node methodId = some o)
    (unique : o.Unique) :
    t = h.setNode methodId (Integrity.protect .frozen o) ∧
    t.node source = h.node source ∧ t.node arrayProto = h.node arrayProto ∧
    t.node methodId = some (Integrity.protect .frozen o) ∧
    Integrity.Holds .frozen (Integrity.protect .frozen o) := by
  have ran := Integrity.run_iff.mpr (freeze_run ok).2.2.1
  rw [Integrity.run_set present unique] at ran
  cases ran
  exact ⟨rfl,Heap.node_setNode_other h (by decide) _,
    Heap.node_setNode_other h (by decide) _,Heap.node_setNode present _,
    Integrity.protect_holds _ _⟩

theorem repeat_freeze (ok : freeze h = some t) (present : h.node methodId = some o)
    (unique : o.Unique) :
    Integrity.run Integrity.ordinary t methodId (.set .frozen) = some (.normal true,t) := by
  obtain ⟨eq,_,_,after,_⟩ := active ok present unique
  rw [Integrity.run_set after (Integrity.unique _ unique),Integrity.idempotent,eq]
  dsimp only [Heap.setNode]
  rw [List.set_set]
end JsProof.Test262.ArrayLive
