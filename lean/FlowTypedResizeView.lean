import FlowTypedResizeBlock
import FlowTypedCtorNewData
import ObjectResizableView

/-! A typed array view over a live block is created only after
alignment and both offset bounds have been checked. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
namespace JsProof.Test262.TypedResizeComposition
open Objects.Resizable (Block sample create)
open Objects.TypedArrays (Witness View)
open Flow.Linear (Code require)
open DataViewFlow (Trace)
open TypedArrayFactoryComposition (required)

def openView (i : Nat) (v : View) (b : Block) : Code Unit Witness :=
  require (v.offset % v.element.bytes = 0) <| require (v.offset ≤ b.size) <|
    require (v.endOffset b.size ≤ b.size) (.done (sample i v b))

theorem open_iff {i : Nat} {v : View} {b : Block} {w : Witness} :
    Trace (openView i v b) () w () ↔ create i v b = some w := by
  rw [openView,required,required,required,Trace,Flow.VM.execution_iff,Flow.Runs.done_iff,
    Objects.Resizable.create_iff]
  constructor
  · rintro ⟨align,start,stop,eq,_⟩
    exact ⟨align,⟨start,stop⟩,eq.symm⟩
  · intro good
    exact ⟨good.aligned,good.fits.1,good.fits.2,good.exactView.symm,rfl⟩

end JsProof.Test262.TypedResizeComposition
