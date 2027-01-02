import FlowResizeEditCollect
import Test262IteratorResizeEditSemantics
import FlowResizeEditReader
import FlowTypedRABLogical

/-! A view comparison reads each index from the current buffer. The
full reader instead uses its freshly installed iterator. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ResizeEdit
open IteratorResize (Buffer Region Image owner extent span)
open IteratorResizeCallback (emitted cells)
open IteratorResizeEdit (Job Memory memory base ops)
open TypedArrayResize (format)
open Objects.TypedArrays (Element)
open Objects.Resizable (Block)
open GeneratorMeta (V)
open Flow.Linear (Code effect machine)
open Flow (Runs)
open DataViewFlow (Trace)
variable {e : Element} {le big : Bool} {r : Region} {j : Job}
  {s t u : Buffer} {b d z : Block} {h w : Memory}
open IteratorResizeEdit (Source total)
open IteratorRegrow (Views)
open Values (Datum)
open Flow.Linear (isolate isolate_iff)
variable {src : Source} {vs : Views} {xs : List Datum}

def Observed (vs : Views) (s : Buffer) (e : Element) (le : Bool) (b : Block)
    (xs : List Datum) : Source → Prop
  | .reader => Reading e le s b xs
  | .view x => Trace (ResizeAccess.compare (vs.get x) e le xs) b () b
  | .whole => Trace (ResizeAccess.compare total e le xs) b () b

theorem observed_iff :
    Observed vs s e le b xs src ↔ src.Observed vs s e le b xs := by
  cases src with
  | reader => exact reading_iff
  | view | whole =>
    rw [Observed,ResizeAccess.compare_iff,Source.Observed]
    exact and_iff_left rfl

def inspect (r : Region) (e : Element) (xs : List Datum) : Code Buffer Unit :=
  .read fun s => (isolate (memory s) (ResizeAccess.check r e xs)).bind fun _ => .done ()

theorem inspected (image : Image e le s b) (seen : Trace (ResizeAccess.compare r e le xs) b () b) :
    Runs machine (inspect r e xs) s () s :=
  .read (Runs.bind_iff.mpr ⟨_,_,isolate_iff.mpr
    ⟨(ResizeAccess.check_iff image).mpr ⟨(ResizeAccess.compare_iff.mp seen).1,rfl⟩,rfl⟩,.done⟩)

def check (vs : Views) (e : Element) (xs : List Datum) : Source → Code Buffer Unit
  | .reader => scan 0 xs
  | .view x => inspect (vs.get x) e xs
  | .whole => inspect total e xs

theorem checked (image : Image e le s b) (seen : Observed vs s e le b xs src) :
    Runs machine (check vs e xs src) s () s := by
  cases src with
  | reader => exact Flow.VM.execution_iff.mp ((scan_iff image).mpr (reading_iff.mp seen))
  | view | whole => exact inspected image seen

end JsProof.Test262.ResizeEdit
