import FlowResizeWindowObserve
import FlowLinearIsolate

/-! Execute the preparation and all reads on the selected receiver.
An isolated call returns to the caller without replacing its bindings. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeWindow
open IteratorResize (Buffer Image Region Name extent)
open IteratorRegrow (Views)
open TypedRABWindow (Query Output cut target request initial output sub)
open TypedRABCallback (home selected source)
open Objects.TypedArrays (Witness Element)
open Objects.TypedArrays.Window (Span Method)
open Objects.Resizable (Block)
open Values (Datum)
open Flow.Linear (Code machine effect require require_iff fetch)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le derived : Bool} {r : Region} {s t : Buffer}
  {b d : Block} {a : Span} {q : Query} {vs : Views} {m : Method}
open TypedSetStoreComposition (assertResult assert_iff)
open Flow.Linear (isolate)
variable {W X : Type} {u : W} {o : Output} {xs : List Datum}

def runAt (x : X) (op : Code X Unit) : Code W Unit :=
  (isolate x op).bind fun _ => .done ()

theorem runAt_ok {op : Code X Unit} {x : X} (ran : Trace op x () x) :
    Runs machine (runAt x op) u () u :=
  Runs.bind_iff.mpr ⟨((),x),u,Flow.Linear.isolate_iff.mpr ⟨Flow.VM.execution_iff.mp ran,rfl⟩,.done⟩

def current (q : Query) (r : Region) (s : Buffer) (e : Element) (le : Bool) (b : Block) :
    Code W Unit :=
  let a := cut q r s
  (runAt initial (assertResult (capture q r e b) (.normal a))).bind fun _ =>
    runAt (output r a e b q.method) (compare le q.want)

theorem current_ok (ok : Accepted q r s e le b) : Runs machine (current q r s e le b) u () u :=
  Runs.bind_iff.mpr ⟨(),u,runAt_ok (assert_iff.mpr ok.1),runAt_ok ok.2.2⟩

def rejection (q : Query) (r : Region) (s : Buffer) (e : Element) (b : Block) : Code W Unit :=
  let a := cut q r s
  match q.method with
  | .slice => runAt initial (assertResult (capture q r e b) .typeError)
  | .subarray =>
    (runAt initial (assertResult (capture q r e b) (.normal a))).bind fun _ =>
    (isolate () (view (sub r a) e b)).bind fun ans =>
      match ans.1 with
      | .error failure => require (failure.error = Objects.DataViews.Error.rangeError) (.done ())
      | .ok _ => .blocked "expected a failing subarray constructor"

theorem rejection_ok (ok : Refused q r s e b) : Runs machine (rejection q r s e b) u () u := by
  unfold rejection
  unfold Refused at ok
  dsimp only at ok ⊢
  cases h : q.method <;> rw [h] at ok
  · exact runAt_ok (assert_iff.mpr ok.2.2)
  · obtain ⟨start,_,_,why,error,abort⟩ := ok
    exact Runs.bind_iff.mpr ⟨(),u,runAt_ok (assert_iff.mpr start),
      Runs.bind_iff.mpr ⟨(.error why,()),u,Flow.Linear.isolate_iff.mpr
        ⟨Flow.VM.execution_iff.mp abort,rfl⟩,require_iff.mpr ⟨error,.done⟩⟩⟩

end JsProof.Test262.ResizeWindow
