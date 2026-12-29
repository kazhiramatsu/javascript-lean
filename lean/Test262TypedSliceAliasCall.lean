import ObjectTypedWindowRefresh
import Test262TypedSliceAliasView

/-!
Select the explicit function and return the shared view. The slice
argument is 3 but the returned view covers four elements.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSliceAlias
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot)
open TypedArrays.Window (Forward Prepared Request Span)
open TypedSpecies (Input original resultId sourceBuffer selection)
open TypedArraySetup (factories tracks)
open TypedArrayResize (format)

open TypedArrays.Species (Produced)
open TypedArrays.Window (Invoked)
open TypedSpecies (customId)
open TypedSpeciesDefault (returned)

def query : Request := ⟨.slice,num 1,num 4⟩
def cut : Span := ⟨1,4,false⟩

def methods (e : Element) (f : Factory) := returned customId (.size 3) (dst e f) id

variable {e : Element} {f : Factory} {p : Program} {le : Bool} {mem : Bytes}

theorem allocated (p : Program) (e : Element) (f : Factory) :
    Produced (methods e f) (original p.input e f) (.size 3) chosen
      (.normal (dst e f),chosen) :=
  TypedSpeciesDefault.produced (src:=original p.input e f) (args:=.size 3) (dst:=dst e f)
    selectionOrder.2 ⟨⟨4,length e f,show 3 ≤ 4 by decide⟩,rfl⟩ id

structure Called (p : Program) (e : Element) (f : Factory) : Prop where
  receiver : (original p.input e f).length = some 6
  lookup : TypedSpecies.Inherited (p.input.sample.request.layout e f) .slice
  target : Prepared (TypedWindow.ops .absent) (original p.input e f) query TypedWindow.initial
    (.normal cut,TypedWindow.initial)
  set : Objects.Set TypedSpecies.call start 0 SpeciesConstructor.ctorKey (.object 3)
    (.object 0) 4 (.normal true,chosen)
  species : SpeciesConstructor.Selected selection chosen 0 (.normal customId,chosen)
  region : TypedArrays.Region.Constructed (region e f) resultId () (.ok (dst e f),())
  created : Produced (methods e f) (original p.input e f) (.size 3) chosen
    (.normal (dst e f),chosen)
  shared : (dst e f).view.buffer = (original p.input e f).view.buffer
  size : (dst e f).length = some 4
  different : (dst e f).id ≠ (original p.input e f).id
  invoke : Invoked (methods e f) (original p.input e f) cut chosen
    (.normal (.copy (dst e f) (original p.input e f) 1 3),chosen)

theorem called (ready : TypedArrayIndex.Prepared p.input.sample e f le mem) : Called p e f := by
  have size : (original p.input e f).length = some 6 := TypedSpecies.length ready
  refine ⟨size,TypedSpecies.lookup _ _,(TypedWindow.evaluated ready).mp ?_,
    selectionOrder.1,selectionOrder.2,view e f,allocated p e f,rfl,length e f,
    (by decide : (10 : Nat) ≠ 0),.normal (allocated p e f) ⟨?_,rfl⟩⟩
  · change TypedWindow.evaluate .absent 6 (tracks f) query = _
    cases tracks f <;> kernel_rfl
  · exact TypedArrays.Window.Refreshed.bytes (n:=6) (by decide : 0 < cut.count) size
end JsProof.Test262.TypedSliceAlias
