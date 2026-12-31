import Test262FunctionComputedNameInstance

/-! Queries before new are restricted to obj. Later queries may use the constructedObject or the prototype retrieved from the class. The snapshot returned by getOwnPropertyDescriptor never replaces its source accessor. -/
set_option backward.match.sparseCases false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.FunctionComputedName
open Objects
open Values (Datum Text)
open FunctionSurface (num key ascii flag V Store)
open FunctionStorage (infoName)

open FunctionMetadata (projected)
open FunctionSurface (read call)

inductive Scene where
  | literal (s : FunctionMetadata.State)
  | ready (r : Instance)

def Scene.heap : Scene → Store
  | .literal s => projected s
  | .ready r => projected r.state

def resolve : Scene → Location → Option ObjectId
  | .literal _,.object => some obj
  | .ready r,.constructedObject => some r.self
  | .ready r,.prototype => do
    let .object p ← read (projected r.state) r.ctor (key "prototype") | none
    guard (decide (p = r.proto))
    return p
  | _,_ => none

inductive Address : Scene → Location → ObjectId → Prop where
  | object : Address (.literal s) .object obj
  | instanceValue : Address (.ready r) .constructedObject r.self
  | prototype {r : Instance}
      (got : Get call (projected r.state) r.ctor (key "prototype") (.object r.ctor) 4
        (.normal (.object r.proto),projected r.state)) :
      Address (.ready r) .prototype r.proto

theorem address {s loc id} (ok : resolve s loc = some id) : Address s loc id := by
  cases s with
  | literal s =>
    cases loc <;> cases ok
    exact .object
  | ready r =>
    cases loc with
    | object => cases ok
    | constructedObject => cases ok;exact .instanceValue
    | prototype =>
      obtain ⟨v,got,k⟩ := Assign.bind_some_iff.mp ok
      cases v with
      | object i =>
        obtain ⟨_,hit,k⟩ := Assign.bind_some_iff.mp k
        cases k
        have eq : id = r.proto := of_decide_eq_true (guarded hit)
        rw [eq] at got
        rw [eq]
        exact .prototype (FunctionSurface.read_get got)
      | _ => cases k

end JsProof.Test262.FunctionComputedName
