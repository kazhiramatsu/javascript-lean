import FlowTypedArrayBrandEntry

/-!
Direct calls retain the base object. For Function.prototype.call the
first evaluated argument supplies this and is removed from the tail.
Construct checks use the constructor slot rather than the call slot.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayBrandComposition
open Objects Flow.Linear TypedArrayBrands
open DataViewFlow (Trace scriptPlan allocate buffer assignName)
variable {h t u : Store} {args more : List Atom} {actuals : List V} {v base : V}
  {r : Ref} {kind : Dispatch} {probe : Probe} {event : Observation}
  {s : Statement} {out : Option Observation} {xs ys p : TypedArrayBrands.Program}
  {es : List Observation} {strict : Bool}


def applied (fn receiver : V) (values : List V) : Code Store Observation :=
  .read fun h =>
    if !h.callable fn then .done (.fail .callable)
    else match fn with
    | .object id => fetch (h.node id) fun object =>
      match object with
      | .abstractCtor => .done (.fail .abstractBody)
      | .method entry => method receiver values entry.route
      | _ => .blocked "unsupported callable"
    | _ => .blocked "callable without object"

theorem applied_eq (fn receiver : V) (values : List V) (h : Store) :
    effect (applied fn receiver values) h = do
      let result ← call h fn receiver values
      return (result,h) := by
  rw [applied,effect,TypedArrayBrands.call.eq_def]
  split
  · rfl
  · cases fn with
    | object id =>
      dsimp only
      cases h.node id with
      | none => rfl
      | some obj =>
        cases obj with
        | method entry => exact method_eq receiver values entry.route h
        | _ => rfl
    | _ => rfl

def send (kind : Dispatch) (fn base : V) (values : List V) : Code Store Observation :=
  match kind with
  | .construct => .read fun h =>
    if !h.constructible fn then .done (.fail .constructor)
    else if fn = Objects.Value.object abstractId then .done (.fail .abstractBody)
    else .blocked "unsupported constructor"
  | .direct => applied fn base values
  | .call => .read fun h => insist (h.callable fn)
      (match values with
       | [] => applied fn .undef []
       | self::tail => applied fn self tail)

theorem send_eq (kind : Dispatch) (fn base : V) (values : List V) (h : Store) :
    effect (send kind fn base values) h = do
      let result ← dispatch h fn base values kind
      return (result,h) := by
  cases kind with
  | direct => exact applied_eq fn base values h
  | construct =>
    rw [send,effect,dispatch]
    split
    · rfl
    · split <;> rfl
  | call =>
    rw [send.eq_def,dispatch.eq_def]
    dsimp only
    rw [effect]
    cases h.callable fn with
    | false => rfl
    | true =>
      cases values with
      | nil => exact applied_eq fn .undef [] h
      | cons self tail => exact applied_eq fn self tail h

theorem send_iff {fn : V} :
    Trace (send kind fn base actuals) h event t ↔ dispatch h fn base actuals kind = some event ∧ t = h := by
  rw [Trace,trace_iff,send_eq]
  constructor
  · intro ok
    obtain ⟨_,found,ran⟩ := Assign.bind_some_iff.mp ok
    cases ran
    exact ⟨found,rfl⟩
  · rintro ⟨found,rfl⟩
    rw [found]
    rfl

end JsProof.Test262.TypedArrayBrandComposition
