import Test262FunctionNameMethodPlacement

/-! GetOwnPropertyDescriptor captures a fresh descriptor before reading
the selected data/get/set field. Accessor functions are never called. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionNameMethod
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V)
open FunctionHeritage (take tight)
open JsProof.Test262.Runtime (Tokens Lexeme Input)
open FunctionAnonymousBinding (scanBody)
open FunctionNameProperty (Name methods symbols Spells)
open FunctionMetadata (Role Label Resolved)
open Objects.RegExpDisplay (Original Render)

open FunctionNameProperty (installed)
def captured (r : Render) (p : Plan) (k : Name) :=
  ((heap r p).allocate (DescriptorScripts.attributes (p.access k))).2

theorem own (r : Render) (p : Plan) (found : k ∈ methods) :
    (p.target r).own (k.keyAt r) = some (p.access k) :=
  installed r p.access p.place.owner found

theorem snapshot (r : Render) (p : Plan) (found : k ∈ methods) :
    FunctionStorage.Captured (heap r p) 0 (k.keyAt r) 12 (captured r p k) := by
  apply FunctionStorage.captured
  unfold FunctionStorage.capture
  refine Assign.bind_some_iff.mpr ⟨_,(selected r p).1,?_⟩
  exact Assign.bind_some_iff.mpr ⟨_,own r p found,rfl⟩

theorem field (p : Plan) (k : Name) :
    (DescriptorScripts.attributes (p.access k)).own p.mode.field = some (.fresh (.object k.id)) := by
  obtain ⟨_,mode⟩ := p
  cases mode <;> rfl

theorem lookup (r : Render) (p : Plan) (k : Name) :
    Get FunctionSurface.call (captured r p k) 12 p.mode.field (.object 12) 1
      (.normal (.object k.id),captured r p k) := by
  refine ⟨_,.own ?_ (field p k),.data⟩
  exact Heap.node_allocate (heap r p) _

theorem observed (r : Render) (p : Plan) (k : Name) :
    let h := captured r p k
    Get FunctionSurface.call h k.id (key "name") (.object k.id) 1
      (.normal (.primitive (.text (p.name r k))),h) := by
  exact ⟨_,.own (Heap.allocate_preserves (method_slot r p k) _)
    (FunctionMetadata.slots_name ..),.data⟩

end JsProof.Test262.FunctionNameMethod
