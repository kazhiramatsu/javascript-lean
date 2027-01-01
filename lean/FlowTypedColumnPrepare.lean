import FlowTypedColumnWrites

/-!
A literal column is allocated first. Validate the view and check its
extent before reducing the writes. The canonical output consists of a
converted column and an ordered history, independent of the NaN payload.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option autoImplicit false
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TypedColumnPlans
open Values Objects Flow.Linear
open TypedArrays (Element Witness)
open TypedArrayFamily (Factory)
open TypedArrayResize (format)
open TypedArrayIndex (converted)
open ByteConversions (Column)
open TypedColumn (update Writes Built input witness image)
open DataViewFlow (Trace)
open DataViews (History Encoding Admits)
variable {i : Nat} {w : Witness} {le : Bool} {x y : Datum} {s t : History}
  {xs ys zs : Column} {e : Element} {f : Factory}


open TypedArrayFactoryComposition (build build_iff required followed)
open TypedSearchComposition (source source_iff)

def prepare (xs : Column) (e : Element) (f : Factory) (le : Bool) :
    Code Unit (Column × History) :=
  (source (.list xs)).bind fun _ =>
  (build ((input true xs).sample e).request e f).bind fun view =>
  Flow.Linear.require (view.length = some xs.length) <|
    isolate [] (writes view le 0 xs)

theorem prepared_iff :
    Trace (prepare xs e f le) () (ys,t) () ↔ Built true xs ys e f le t := by
  rw [prepare,followed,source_iff (e:=e)]
  constructor
  · rintro ⟨start,buildRun⟩
    obtain ⟨v,⟨⟩,made,body⟩ := Flow.Runs.bind_iff.mp (Flow.VM.execution_iff.mp buildRun)
    obtain ⟨ready,rfl⟩ := build_iff.mp (Flow.VM.execution_iff.mpr made)
    obtain ⟨length,written⟩ := require_iff.mp body
    exact ⟨start,ready,length,writes_iff.mp (Flow.VM.execution_iff.mpr (isolate_iff.mp written).1)⟩
  · intro done
    exact ⟨done.source,Flow.VM.execution_iff.mpr (Flow.Runs.bind_iff.mpr
      ⟨_,(),Flow.VM.execution_iff.mp (build_iff.mpr ⟨done.allocated,rfl⟩),require_iff.mpr
        ⟨done.size,isolate_iff.mpr ⟨Flow.VM.execution_iff.mp (writes_iff.mpr done.writes),rfl⟩⟩⟩)⟩

theorem nonvacuous (run : Trace (prepare xs e f le) () (ys,t) ()) :
    Admits DataViews.Update.word t := (prepared_iff.mp run).admits

theorem payload_independent (run : Trace (prepare xs e f le) () (ys,t) ())
    {a b : Encoding} (left : Admits a t) (right : Admits b t) (inside : i < xs.length) :
    (image true xs e f le a t).value i = (image true xs e f le b t).value i :=
  (prepared_iff.mp run).invariant left right inside

end JsProof.Test262.TypedColumnPlans
