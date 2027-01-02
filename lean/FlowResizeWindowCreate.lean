import FlowResizeWindowSpecies
import FlowResizeStableTyped

/-! Selection and fresh typed allocation precede the reload. A copy
transfers bytes to a distinct buffer, while a view retains its source. -/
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
open TypedWindowComposition (Clone clone_iff)
open TypedSpeciesDefault (fresh)
open TypedSpecies (resultId)
open TypedRABWindow (Construct)

def Created (r : Region) (a : Span) (e : Element) (b : Block) : Method → Prop
  | .slice =>
    let src := r.record e b
    let dst := fresh e a.count
    Trace (ResizeStable.validate src) () (.normal src) () ∧
    (∀ derived, Picked derived ∧ Trace (ResizeClosure.create src a.count derived) () () () ∧
      Trace (reload r a e b) (selected derived)
        (.normal (if a.count = 0 then .empty dst else .copy dst src a.first a.count))
        (selected derived)) ∧
    Clone src dst a b.data (output r a e b .slice).data ∧
    (∀ i, (output r a e b .slice).data 0 i = b.data 0 i) ∧
    (output r a e b .slice).resizable = false
  | .subarray =>
    let u := sub r a
    a.arguments (r.view e) .subarray = TypedRABWindow.arguments u e ∧
    Trace (view u e b) () (.ok (target u e b)) () ∧
    a.alias (r.record e b) resultId = target u e b ∧
    (∀ derived, Picked derived ∧ Shared r a e b derived) ∧
    (output r a e b .subarray).witness.view.buffer = (r.view e).buffer ∧
    (output r a e b .subarray).resizable = true

theorem created_iff : Created r a e b m ↔ Construct r a e b m := by
  cases m with
  | slice =>
    constructor
    · rintro ⟨valid,make,copied,other,size⟩
      exact ⟨ResizeStable.validate_iff.mp valid,fun d => ⟨picked_iff.mp (make d).1,
        ResizeClosure.create_iff.mp (make d).2.1⟩,reload_iff.mp (make false).2.2,
        clone_iff.mp copied,other,size⟩
    · rintro ⟨valid,make,loaded,copied,other,size⟩
      exact ⟨ResizeStable.validate_iff.mpr valid,fun d => ⟨picked_iff.mpr (make d).1,
        ResizeClosure.create_iff.mpr (make d).2,reload_iff.mpr loaded⟩,
        clone_iff.mpr copied,other,size⟩
  | subarray =>
    constructor
    · rintro ⟨args,ran,aliasing,make,buffer,size⟩
      exact ⟨args,view_iff.mp ran,aliasing,
        fun d => ⟨picked_iff.mp (make d).1,shared_iff.mp (make d).2⟩,buffer,size⟩
    · rintro ⟨args,ran,aliasing,make,buffer,size⟩
      exact ⟨args,view_iff.mpr ran,aliasing,
        fun d => ⟨picked_iff.mpr (make d).1,shared_iff.mpr (make d).2⟩,buffer,size⟩

end JsProof.Test262.ResizeWindow
