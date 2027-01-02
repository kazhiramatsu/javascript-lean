import JModelModuleAwaitLiteral

/-!
The result is specifically the expected namespace object. Recover one
additional request and preservation of all earlier promise lookups
from a successful run with a quiet input batch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.AwaitObject
open Test262 Test262.DynamicAwaitLiteral
open DynamicActive (Batch)
open DynamicActiveComposition (Code)
open Flow (Runs)
open Flow.Linear (machine)
open Values (Text)
variable {W : Type} {x y : W} {s t : Batch} {path left right : Text}
  {early l r : Bool} {id : Nat}

def request (path : Text) (early : Bool) (id : Nat) : Code W Unit :=
  (AwaitLiteral.waitFor path early (result id)).bind fun
  | .fulfilled (.object actual) =>
    if actual = id then .done () else .blocked "different namespace"
  | _ => .blocked "namespace was not fulfilled"

theorem request_iff : Runs machine (request path early id) (x,s) () (y,t) ↔
    DynamicAwaitLiteral.load s path early id = some t ∧ x = y := by
  rw [Flow.Linear.runs_iff,request,Flow.Linear.sequence,AwaitLiteral.wait_eq,
    DynamicAwaitLiteral.load]
  cases DynamicAwaitLiteral.wait s path early (result id) with
  | none => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
  | some pair =>
    obtain ⟨u,out⟩ := pair
    cases out with
    | rejected => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
    | fulfilled v =>
      cases v with
      | object actual =>
        dsimp only [Option.map_some,Option.bind_eq_bind,Option.bind_some,guard]
        by_cases same : actual = id
        · rw [ite_eq_left same,ite_eq_left same]
          exact ⟨fun eq => by cases eq; exact ⟨rfl,rfl⟩,
            fun ⟨eq,e⟩ => by cases eq; cases e; rfl⟩
        · rw [ite_eq_right same,ite_eq_right same]
          exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩
      | _ => exact ⟨fun h => (nomatch h),fun h => nomatch h.1⟩

theorem advanced (ready : Ready s) (h : Runs machine (request path early id) (x,s) () (y,t)) :
    Advanced s t path (result id) := by
  obtain ⟨u,sent,done⟩ := ready.object path early id
  cases Option.some.inj ((request_iff.mp h).1.symm.trans sent)
  exact done

def pair (left right : Text) (l r : Bool) : Code W Unit :=
  (request left l 0).bind fun _ => request right r 1

theorem pair_iff : Runs machine (pair left right l r) (x,s) () (y,t) ↔
    (∃ u, DynamicAwaitLiteral.load s left l 0 = some u ∧
      DynamicAwaitLiteral.load u right r 1 = some t) ∧ x = y := by
  rw [pair,Runs.bind_iff]
  constructor
  · rintro ⟨_,⟨z,u⟩,a,b⟩
    exact ⟨⟨u,(request_iff.mp a).1,(request_iff.mp b).1⟩,
      (request_iff.mp a).2.trans (request_iff.mp b).2⟩
  · rintro ⟨⟨u,a,b⟩,rfl⟩
    exact ⟨(),(x,u),request_iff.mpr ⟨a,rfl⟩,request_iff.mpr ⟨b,rfl⟩⟩

theorem serial (ok : Ready s) (h : Runs machine (pair left right l r) (x,s) () (y,t)) :
    ∃ u, DynamicAwaitLiteral.load s left l 0 = some u ∧ Advanced s u left (result 0) ∧
      DynamicAwaitLiteral.load u right r 1 = some t ∧ Advanced u t right (result 1) := by
  obtain ⟨_,⟨_,u⟩,a,b⟩ := Runs.bind_iff.mp h
  have next := advanced ok a
  exact ⟨u,(request_iff.mp a).1,next,(request_iff.mp b).1,advanced next.quiet b⟩

end JsProof.JSCert.Registered.AwaitObject
