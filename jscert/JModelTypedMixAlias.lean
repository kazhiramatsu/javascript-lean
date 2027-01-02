import JModelAsyncMachine
import FlowTypedSetTablesEntry
import FlowTypedSetSameResizeSeed
import FlowTypedRegionConversions
import FlowTypedStorageIndexed
import Test262TypedMixedSetStage

/-!
Use actual typed-array constructors both for the endian probe and for
the source view sharing storage with a differently typed destination.
Retain the initial write through that view before the copy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.JSCert.Registered.TypedMixAlias
open Test262 Objects Test262.TypedMixedSet
open Objects.TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features)
open DataViews (Bytes)
open TypedSetGate.Id (typedSrc)
open TypedSetTablesComposition (Written written_iff)
open TypedRegionComposition (construct construct_iff)
open AsyncMachine (Ends)
open Flow.Linear (Code effect)
variable {p : TypedMixedSet.Input} {e : Element} {f : Factory} {le : Bool}

def offset : TypedRegionComposition.Steps Unit := ⟨.done (.ok 0),none⟩

theorem probe_models : TypedRegionComposition.Implements offset Endian.arg :=
  ⟨fun _ => rfl,trivial⟩

def Probe (le : Bool) :=
  Written Endian.wide le 0 [Endian.one] DataViews.zeros (Endian.heap le) ∧
  Endian.wide.length = some 1 ∧ Endian.wide.view.buffer = Endian.bytes.view.buffer ∧
  Ends (construct Endian.arg typedSrc offset) () (.ok Endian.bytes) () ∧
  Endian.bytes.length = some 2 ∧
  (∀ (S : Type) (call : Calls S) (h : Heap S) (fuel : Nat),
    TypedStorage.Read call ⟨Endian.bytes,le,Endian.heap le⟩ h (Assign.indexKey 0)
      (.object Endian.bytes.id) fuel (.normal (.primitive (.number (Endian.value le)))) h) ∧
  (!(Endian.value le).strictEqual (.ofNat 0)) = le

theorem probe_iff : Probe le ↔ Endian.Detected le := by
  constructor
  · rintro ⟨write,live,alias,made,size,read,test⟩
    exact ⟨written_iff.mp write,live,alias,(construct_iff probe_models).mp made,size,
      fun S call h n => TypedStorage.read_iff.mp (read S call h n),test⟩
  · intro ok
    exact ⟨written_iff.mpr ok.init,ok.live,ok.alias,(construct_iff probe_models).mpr ok.created,
      ok.length,fun S call h n => TypedStorage.read_iff.mpr (ok.read S call h n),ok.tested⟩

def window : TypedRegionComposition.Steps Unit := ⟨.done (.ok 0),some (.done (.ok 2))⟩

theorem alias_models (p : TypedMixedSet.Input) (e : Element) (f : Factory) :
    TypedRegionComposition.Implements window (aliasInput p e f) :=
  ⟨fun _ => rfl,show DataViewFlow.Converts (.done (.ok 2)) (fun s : Unit => (.ok 2,s)) from
    fun _ => rfl⟩

def Shared (p : TypedMixedSet.Input) (e : Element) (f : Factory) :=
  let src := source p e
  let dst := target p e f
  Ends (construct (aliasInput p e f) typedSrc window) () (.ok src) () ∧
  src.view.buffer = dst.view.buffer ∧ TypedSetCopy.Pair src dst 2 p.sample.length ∧
  src.view.element ≠ dst.view.element ∧
  TypedArrays.Species.big src.view.element = TypedArrays.Species.big dst.view.element

theorem shared_iff : Shared p e f ↔ Aliased p e f := by
  constructor
  · rintro ⟨made,same,pair,diff,family⟩
    exact ⟨(construct_iff (alias_models ..)).mp made,same,pair,diff,family⟩
  · intro ok
    exact ⟨(construct_iff (alias_models ..)).mpr ok.created,ok.same,ok.views,ok.different,ok.family⟩

def Seeded (p : TypedMixedSet.Input) (e : Element) (le : Bool) :=
  TypedSetSameResizeComposition.Assigned (source p e) le 0 p.assigned
    (bytesOf p e le) (touched p e le) ∧
  (TypedArrayIndex.Snapshot.mk (source p e) le (touched p e le)).value 0 = .primitive p.assigned

theorem seeded_iff : Seeded p e le ↔ Assigned p e le := by
  rw [Seeded,TypedSetSameResizeComposition.assigned_iff]
  exact ⟨fun ⟨a,b⟩ => ⟨a,b⟩,fun ok => ⟨ok.set,ok.read⟩⟩

end JsProof.JSCert.Registered.TypedMixAlias
