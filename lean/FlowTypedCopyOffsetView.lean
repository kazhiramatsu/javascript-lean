import FlowTypedGetterView
import Test262TypedCopyOffset

/-! Read the original buffer and element width and construct the
second receiver at an offset of one element. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCopyOffsetComposition
open TypedCopyOffset (Program base aliasView second arguments size heap receiver)
open TypedArrayStates (targetId bufferId)
open TypedArrayFamily (Factory Family Features Visits)
open Objects.TypedArrays (Element)
open Objects.DataViews (Bytes)
open Objects.ArrayRange (Copy)
open TypedStaticStore (record)
open Flow.Linear (Code machine)
open DataViewFlow (Trace)
variable {n : Nat} {p : Program} {e : Element} {f : Factory} {c : Copy}
  {le : Bool} {h t : Bytes}
open TypedGetterComposition (Metadata FactoryRead factory_iff width_iff)
open TypedArrayBrands (number)
open TypedRegionComposition (construct construct_iff)

def view (n : Nat) (e : Element) (f : Factory) :=
  construct (arguments n e f) (targetId+1) ⟨.done (.ok e.bytes),none⟩

theorem view_iff :
    Trace (view n e f) () (.ok (second n e f)) () ↔
      Objects.TypedArrays.Region.Constructed (arguments n e f)
        (targetId+1) () (.ok (second n e f),()) :=
  construct_iff (p:=arguments n e f) (x:=⟨.done (.ok e.bytes),none⟩) ⟨fun _ => rfl,trivial⟩

structure Created (n : Nat) (e : Element) (f : Factory) : Prop where
  buffer : FactoryRead n e f .buffer (.object bufferId)
  width : Metadata e "BYTES_PER_ELEMENT" (number e.bytes)
  converted : TypedGetter.Exact e.bytes
  built : Trace (view n e f) () (.ok (second n e f)) ()
  size : (second n e f).length = some (n-1)

theorem created_iff : Created n e f ↔ TypedCopyOffset.Created n e f :=
  ⟨fun x => ⟨factory_iff.mp x.buffer,width_iff.mp x.width,x.converted,view_iff.mp x.built,x.size⟩,
   fun x => ⟨factory_iff.mpr x.buffer,width_iff.mpr x.width,x.converted,view_iff.mpr x.built,x.size⟩⟩

end JsProof.Test262.TypedCopyOffsetComposition
