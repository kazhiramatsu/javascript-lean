import FlowDataViewEvents
import FlowSeries
import FlowLinearGuard
import Test262TypedArraySetup

/-!
The constructor helper can allocate several scratch buffers before
returning a final one. Keep every allocation, resize and zero-copy
bound check in source order. The setup requires available resources.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedArrayFactoryComposition
open Objects TypedArrays TypedArraySetup Flow.Linear
open TypedArrayFamily (Factory address)
open TypedArrayStates (Layout target targetId bufferId)
open DataViewFlow (Trace)
variable {q : Request} {kind : Element} {f : Factory} {x y : Extent}
  {xs ys : List Action} {w : Witness}


def step : Action → Code Extent Unit
  | .allocate n maximum =>
      Flow.Linear.require (n ≤ maximum) (.write ⟨n,maximum⟩ (.done ()))
  | .resize n => .read fun x =>
      let changed := x.resize n true
      insist changed.1 (.write changed.2 (.done ()))
  | .copyZeroes n => .read fun x => Flow.Linear.require (n ≤ x.bytes) (.done ())

def execute := Flow.Series.compile step

theorem execute_eq (as : List Action) (x : Extent) :
    store (execute as) x = perform as x := by
  induction as generalizing x with
  | nil => rfl
  | cons head tail ih =>
    change store ((step head).bind fun _ => execute tail) x = _
    rw [store_then]
    cases head with
    | allocate n m =>
      rw [perform,step,Flow.Linear.require]
      by_cases fits : n ≤ m
      · rw [ite_eq_left fits,ite_eq_left fits]
        exact ih _
      · rw [ite_eq_right fits,ite_eq_right fits]
        rfl
    | resize n =>
      rw [perform,step,store_read]
      dsimp only
      rw [insist]
      cases (x.resize n true).1 with
      | false => rfl
      | true => exact ih _
    | copyZeroes n =>
      rw [perform,step,store_read,Flow.Linear.require]
      by_cases fits : n ≤ x.bytes
      · rw [ite_eq_left fits,ite_eq_left fits]
        exact ih _
      · rw [ite_eq_right fits,ite_eq_right fits]
        rfl

theorem execute_iff : Trace (execute xs) x () y ↔ perform xs x = some y := by
  rw [Trace,store_trace,execute_eq]

theorem append :
    Trace (execute (xs ++ ys)) x () y ↔
      ∃ z, Trace (execute xs) x () z ∧ Trace (execute ys) z () y :=
  Flow.Series.trace_append

end JsProof.Test262.TypedArrayFactoryComposition
