import FlowDataViewReflectDispatch

/-!
The offset method is looked up before the call. Only a successful
lookup of a callable object commits the lookup's private heap.
Non-numeric results still retain all effects of invoking the method.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.DataViewReflectComposition
open Objects Objects.DataViews Objects.DataViews.Construction Flow.Linear DataViewConstruct
open Flow.OrdinaryAccess (Dispatcher Dispatches)
open DataViewFlow (Trace)
variable {p : DataViewConstruct.Program} {h t : State} {resource strict host : Bool}
  {out : Except Fault Construction.View}


abbrev Index := DataViewFlow.Coerce State Nat

def number (n : Nat) : Index := .done (toIndex (Values.Number.ofNat n))

def consume : Reply → Index
  | .normal (.primitive (.number n)) => .done (toIndex n)
  | _ => .done (.error .typeError)

def coerceOffset (p : DataViewConstruct.Program) (resource : Bool) : Index :=
  if p.viaObject then
    (query p resource offsetObject valueKey 1).bind fun
      | some (.normal (.object fn),s) =>
        .write s ((fire p resource fn (.object offsetObject) []).bind consume)
      | _ => .done (.error .typeError)
  else number p.offset

theorem coerced (p : DataViewConstruct.Program) (resource : Bool) :
    DataViewFlow.Converts (coerceOffset p resource) (offsetIndex p resource) := by
  intro s
  rw [coerceOffset,offsetIndex]
  split
  · rw [Flow.Linear.sequence,query_eq]
    dsimp only [Bind.bind,Option.bind]
    cases Objects.get (dispatch p resource) s offsetObject valueKey (.object offsetObject) 1 with
    | none => rfl
    | some pair =>
      obtain ⟨result,t⟩ := pair
      cases result with
      | throwValue | typeError => rfl
      | normal x =>
        cases x with
        | symbol | primitive => rfl
        | object fn =>
          dsimp only
          rw [effect,Flow.Linear.sequence,fire_eq]
          cases dispatch p resource fn (.object offsetObject) [] t with
          | mk result last =>
            cases result with
            | throwValue | typeError => rfl
            | normal x =>
              cases x with
              | symbol | object => rfl
              | primitive v => cases v <;> rfl
  · rfl

theorem counted (p : DataViewConstruct.Program) (resource : Bool) :
    DataViewCreation.Counts (p.count.map number) (input p resource).count := by
  dsimp only [input]
  cases p.count with
  | none => exact .absent
  | some n => exact .supplied (fun _ => rfl)

end JsProof.Test262.DataViewReflectComposition
