import FlowDataViewPrimitiveMethods
import FlowLinearOptional

/-!
Capture the receiver slots before coercion. A failed brand check has no
coercion effects. For a known DataView the index plan runs exactly once,
and its complete heap, exception and observation log are kept.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewPrimitiveComposition
open Objects Objects.DataViews DataViewPrimitive Flow.Linear
open DataViewBytes (World Event)
open DataViewFlow (Trace)
variable {p : DataViewPrimitive.Program} {w u : World} {id : ObjectId} {t : Test}
  {r : Reply} {e : Event} {ts : List Test} {events : List Event} {evidence : Evidence}
  {slot : Slot} {strict : Bool}


abbrev SlotAt (w : World) (id : ObjectId) (slot : Slot) :=
  DataViewTable.slots w.scope.heap id = some slot

def getter (w : World) (id : ObjectId) (t : Test) :
    Code Unit (Reply × Except Failure Access) :=
  match DataViews.read (DataViewTable.slots w.scope.heap) (.object id) with
  | none => .blocked "unbranded primitive-test receiver"
  | some (i,v) =>
    (isolate (initial t.hooks) (convertIndex t.hooks)).bind fun r =>
      fetch (toOffset r.1) fun offset =>
        match offset with
        | .error err => .done (r,.error (.index err))
        | .ok n =>
          (isolate r.2 (DataViewFlow.position ⟨false,t.format⟩ (input w offset r.2)
            i v n none)).bind fun result => .done (r,result.1)

theorem missing (absent : DataViewTable.slots w.scope.heap id = none) :
    getter w id t = .blocked "unbranded primitive-test receiver" := by
  rw [getter,DataViews.read,absent];rfl

theorem resolved (hit : SlotAt w id slot) (t : Test) (offset : Offset) (after : ResultHeap) :
    request w id t offset after =
      match offset with
      | .error err => (.error (.index err),after)
      | .ok n => DataViews.finish ⟨false,t.format⟩ (input w offset after) id slot n none after := by
  rw [request,prepare,DataViews.read,hit]
  cases offset <;> rfl

theorem preserved (hit : SlotAt w id slot) (t : Test) (offset : Offset) (after : ResultHeap) :
    (request w id t offset after).2 = after := by
  rw [resolved hit]
  cases offset with
  | error => rfl
  | ok n =>
    dsimp only [DataViews.finish]
    split <;> rfl

theorem getter_eq (hit : SlotAt w id slot) (t : Test) :
    effect (getter w id t) () = do
      let r ← convert t.hooks
      let index ← toOffset r.1
      return ((r,(request w id t index r.2).1),()) := by
  have slotRead : DataViews.read (DataViewTable.slots w.scope.heap) (.object id) =
      some (id,slot) := by rw [DataViews.read,hit]; rfl
  rw [getter,slotRead]
  dsimp only
  rw [sequence,isolate_eq,conversion_eq]
  cases convert t.hooks with
  | none => rfl
  | some r =>
    dsimp only [Option.map,Bind.bind,Option.bind]
    rw [Flow.Linear.lookup]
    cases toOffset r.1 with
    | none => rfl
    | some index =>
      dsimp only
      rw [resolved hit]
      cases index with
      | error => rfl
      | ok n =>
        dsimp only [Bind.bind,Option.bind]
        rw [sequence,isolate_eq,DataViewFlow.position_eq]
        rfl

end JsProof.Test262.DataViewPrimitiveComposition
