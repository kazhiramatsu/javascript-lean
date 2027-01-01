import FlowDataViewBytesObserve

/-!
Only a normal reply can be captured. For a named result, look up
freshness after the call and then install the returned value. Neither
the capture nor a lifted scope transaction changes existing byte logs.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewBytesComposition
open Objects Objects.DataViews Flow.Linear DataViewBytes
open DataViewFlow (Trace scriptPlan)
open DataViewRange (State Hook)
variable {h t u : World} {s : State} {act : DataViewBytes.Action} {event : Event} {out : Option Event}
  {xs ys p : DataViewBytes.Program} {es pre post : List Event} {strict : Bool}
  {source : DataViewBytes.Source} {a : Access} {w : Update} {v : V}


variable {sink : Option (String × Bool)}

def capturePlan (sink : Option (String × Bool)) (event : Event) : Code State Unit :=
  match event.reply with
  | .error _ => .blocked "uncaught exception"
  | .ok v =>
    match sink with
    | none => .done ()
    | some (name,fresh) =>
      .read fun s => Flow.Linear.require ((s.heap.lookup name).isNone = fresh)
        (DataViewFlow.heap.lift id (DataViewFlow.assignName name v))

theorem capture_eq (sink : Option (String × Bool)) (event : Event) (s : State) :
    Flow.Linear.store (capturePlan sink event) s = capture s sink event := by
  rw [capturePlan,capture]
  cases event.reply with
  | error => rfl
  | ok v =>
    cases sink with
    | none => rfl
    | some pair =>
      obtain ⟨name,fresh⟩ := pair
      dsimp only
      rw [store_read,store_require]
      apply continue_eq
      intro
      rfl

theorem capture_live {s' : State} (done : capture s sink event = some s') (obj : ObjectId) :
    s'.observe obj = s.observe obj := by
  rw [capture] at done
  cases result : event.reply with
  | error => rw [result] at done; cases done
  | ok v =>
    rw [result] at done
    cases sink with
    | none => cases done; rfl
    | some pair =>
      obtain ⟨name,fresh⟩ := pair
      obtain ⟨_,_,same⟩ := Assign.bind_some_iff.mp done
      cases same
      rfl

theorem store_inside (x : Code State Unit) (h : World) :
    Flow.Linear.store (inside x) h =
      (Flow.Linear.store x h.scope).map (fun t => {h with scope := t}) := by
  rw [Flow.Linear.store,inside_eq,Flow.Linear.store]
  cases effect x h.scope with
  | none => rfl
  | some pair => cases pair; rfl

end JsProof.Test262.DataViewBytesComposition
