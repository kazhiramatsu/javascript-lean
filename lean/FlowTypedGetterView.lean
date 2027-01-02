import FlowTypedGetterDescriptor
import FlowTypedStorageGetter
import FlowTypedRegionConversions
import FlowTypedSliceDetachInstall

/-! Allocate the receiver, perform the conversion at its measured byte
offset, then test the getters against this precise view and capacity. -/
set_option Elab.async false
set_option autoImplicit false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedGetterComposition
open TypedGetter
open TypedArrayInstances (Getter initial)
open TypedArrayBrands (Store Observation number string)
open TypedArrayStates (Layout targetId firstId bufferId target)
open Objects.TypedArrays (Element)
open TypedArrayFamily (Factory Family Features)
open Flow.Linear (Code fetch effect require require_iff)
open Flow (Runs)
open DataViewFlow (Trace)
variable {g : Getter} {h t : Store} {e : Element} {f : Factory}
  {n off : Nat} {trial : Trial} {p : TypedGetter.Program}
open TypedArrayFamily (address projection)
open TypedArraySetup (Request tracks)
open TypedSliceDetachComposition (Allocated allocated_iff)
open GeneratorMeta (key)
variable {v : Objects.Value}

def Metadata (e : Element) (name : String) (v : Objects.Value) :=
  let h := projection e .constructor (.named name)
  ∀ fn : Objects.Calls Unit,
    TypedIntrinsic.Read fn h (address .constructor e) (key name) 1 (.normal v) h

theorem width_iff : Metadata e "BYTES_PER_ELEMENT" (number e.bytes) ↔ Width e :=
  forall_congr' fun _ => TypedIntrinsic.trace_iff

theorem name_iff : Metadata e "name" (string e.name) ↔ Name e :=
  forall_congr' fun _ => TypedIntrinsic.trace_iff

def DirectRead (n : Nat) (e : Element) (g : Getter) (v : Objects.Value) :=
  Allocated (.direct n) e .passthrough ∧
  TypedStorage.Returned ⟨e,0,some n⟩ (.live (n*e.bytes)) g v

theorem direct_iff : DirectRead n e g v ↔ Direct n e g v :=
  and_congr allocated_iff TypedStorage.returned_iff

def FactoryRead (n : Nat) (e : Element) (f : Factory) (g : Getter) (v : Objects.Value) :=
  Allocated (.via n) e f ∧
  TypedStorage.Returned ((Request.via n).layout e f) (.live (n*e.bytes)) g v

theorem factory_iff : FactoryRead n e f g v ↔ Via n e f g v :=
  and_congr allocated_iff TypedStorage.returned_iff

def view (n off : Nat) (e : Element) (f : Factory) :=
  TypedRegionComposition.construct (arg e f n off) targetId
    ⟨.done (Objects.DataViews.toIndex (.ofNat (off*e.bytes))),none⟩

theorem view_iff :
    Trace (view n off e f) () (.ok (source e f n off)) () ↔
      Objects.TypedArrays.Region.Constructed (arg e f n off) targetId ()
        (.ok (source e f n off),()) := by
  unfold view
  exact TypedRegionComposition.construct_iff ⟨fun _ => rfl,True.intro⟩

def Explicit (n off : Nat) (e : Element) (f : Factory) :=
  let l := span e f n off
  Allocated (.via n) e f ∧ (f = .buffer ∨ tracks f = true) ∧
  Trace (view n off e f) () (.ok (source e f n off)) () ∧
  (source e f n off).length = some (n-off) ∧
  ∀ g, TypedStorage.Returned l (.live (n*e.bytes)) g (value l (n-off) g)

theorem explicit_iff : Explicit n off e f ↔ BufferView n off e f :=
  ⟨fun ⟨a,b,c,d,r⟩ => ⟨allocated_iff.mp a,b,view_iff.mp c,d,
      fun key => TypedStorage.returned_iff.mp (r key)⟩,
    fun x => ⟨allocated_iff.mpr x.prepared,x.explicitBuffer,view_iff.mpr x.formed,x.size,
      fun key => TypedStorage.returned_iff.mpr (x.read key)⟩⟩

end JsProof.Test262.TypedGetterComposition
