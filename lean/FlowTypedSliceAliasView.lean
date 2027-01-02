import FlowTypedWindowRefresh
import FlowTypedWindowLookup
import FlowTypedProjectionShape
import FlowTypedRegionConversions
import Test262TypedSliceAlias

/-! The requested slice has three elements but the custom species
returns a four-element view in the same buffer. Its start is exactly
one element past the start of the copied region. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceAliasComposition
open TypedSliceAlias
open TypedSpecies (sourceBuffer resultId customId original selection)
open Objects.TypedArrays (Element Witness)
open Objects.DataViews (Bytes)
open TypedArrayFamily (Factory Features)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
open TypedWindowComposition (find find_iff)
variable {p : TypedSliceAlias.Program} {e : Element} {f : Factory} {le : Bool} {m : Bytes}
open TypedWindowComposition (Inherited issue issue_iff)
open TypedProjectionComposition (Write write_iff)
open TypedSpeciesComposition (fire dispatches returning returning_ok allocate allocate_iff)
open TypedRegionComposition (Steps construct construct_iff)
open TypedCtorNewComposition (expect expect_iff)

def steps (e : Element) : Steps Unit := ⟨.done (.ok (2*e.bytes)),none⟩

theorem converts (e f) : TypedRegionComposition.Implements (steps e) (region e f) :=
  ⟨fun _ => rfl,True.intro⟩

def allocateView (e : Element) (f : Factory) :=
  Trace (construct (region e f) resultId (steps e)) () (.ok (dst e f)) ()

def invoke (p : TypedSliceAlias.Program) (e : Element) (f : Factory) :=
  Flow.TypedWindows.invoke (methods e f) fire (returning customId (.size 3) (dst e f) id)
    (original p.input e f) cut

theorem invoked {out : Objects.Completion Objects.TypedArrays.Window.Transfer} :
    Trace (invoke p e f) chosen out chosen ↔
      Objects.TypedArrays.Window.Invoked (methods e f) (original p.input e f) cut chosen
        (out,chosen) :=
  Flow.TypedWindows.invoked dispatches (returning_ok customId (.size 3) (dst e f) id)

def Selected :=
  Trace (Flow.SpeciesSelection.select selection fire 0) chosen (.normal customId) chosen

theorem selected_iff :
    Selected ↔ Objects.SpeciesConstructor.Selected selection chosen 0 (.normal customId,chosen) := by
  rw [Selected,Trace,Flow.VM.execution_iff,Flow.SpeciesSelection.select_iff (ops:=selection)
    dispatches,Objects.SpeciesConstructor.run_iff]

def Created (p : TypedSliceAlias.Program) (e : Element) (f : Factory) :=
  Trace (allocate customId (.size 3) (dst e f) id (original p.input e f)) chosen
    (.normal (dst e f)) chosen

theorem created_iff :
    Created p e f ↔ Objects.TypedArrays.Species.Produced (methods e f)
      (original p.input e f) (.size 3) chosen (.normal (dst e f),chosen) :=
  Flow.VM.execution_iff.trans allocate_iff

def Call (p : TypedSliceAlias.Program) (e : Element) (f : Factory) :=
  let w := original p.input e f
  Trace (expect (w.length = some 6)) () () () ∧
    Inherited (p.input.sample.request.layout e f) .slice ∧
    Trace (issue .absent w query) TypedWindow.initial (.normal cut) TypedWindow.initial ∧
    Write start Objects.SpeciesConstructor.ctorKey (.object 3) chosen ∧ Selected ∧
    allocateView e f ∧ Created p e f ∧ (dst e f).view.buffer = w.view.buffer ∧
    Trace (expect ((dst e f).length = some 4)) () () () ∧ (dst e f).id ≠ w.id ∧
    Trace (invoke p e f) chosen (.normal (.copy (dst e f) w 1 3)) chosen

theorem call_iff :
    (Trace (find e .slice) () () () ∧ Call p e f) ↔ Called p e f := by
  unfold Call
  dsimp only
  rw [expect_iff,issue_iff,write_iff,selected_iff,allocateView,construct_iff (converts e f),
    created_iff,expect_iff,invoked]
  constructor
  · rintro ⟨found,len,link,cast,assign,pick,view,created,same,size,diff,done⟩
    exact ⟨len,find_iff.mp ⟨found,link⟩,cast,assign,pick,view,created,same,size,diff,done⟩
  · intro ok
    obtain ⟨found,link⟩ := find_iff.mpr ok.lookup
    exact ⟨found,ok.receiver,link,ok.target,ok.set,ok.species,ok.region,ok.created,
      ok.shared,ok.size,ok.different,ok.invoke⟩

end JsProof.Test262.TypedSliceAliasComposition
