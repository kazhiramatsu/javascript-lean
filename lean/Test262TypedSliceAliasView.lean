import Test262TypedSliceAliasRead
import ObjectTypedRegionLaws

/-!
The species function ignores its one length argument and calls
the input constructor with the same buffer and an element-aligned byte
offset. The capacity of the returned view exceeds the requested count.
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

open TypedArrays.Region (Constructed)
open TypedArrays.Window (Bound)
open TypedSpecies (call customId symbol)
open SpeciesConstructor (ctorKey Selected)

def dst (e : Element) (f : Factory) : Witness :=
  ⟨resultId,⟨e,sourceBuffer,2*e.bytes,if tracks f then none else some 4⟩,.live (6*e.bytes)⟩

def region (e : Element) (f : Factory) : TypedArrays.Region.Input Unit :=
  ⟨e,sourceBuffer,!tracks f,fun h => (.ok (2*e.bytes),h),none,fun _ => .live (6*e.bytes)⟩

theorem units (e : Element) : (6*e.bytes-2*e.bytes)/e.bytes = 4 := by
  rw [← Nat.mul_sub_right_distrib,Nat.mul_div_cancel _ e.positive]

theorem view (e : Element) (f : Factory) :
    Constructed (region e f) resultId () (.ok (dst e f),()) := by
  have fits := Nat.mul_le_mul_right e.bytes (show 2 ≤ 6 by decide)
  refine .aligned (start:=2*e.bytes) rfl (Nat.mul_mod_left _ _) (.omitted rfl ?_)
  unfold dst
  cases setting : tracks f with
  | false =>
    have done := TypedArrays.Region.Checked.success (p:=region e f) (i:=resultId) (h:=())
      (size:=6*e.bytes) rfl (TypedArrays.Region.Extent.implicit (start:=2*e.bytes)
        (by change (!tracks f) = true;rw [setting];rfl) (Nat.mul_mod_left _ _) fits)
    change TypedArrays.Region.Checked _ _ _ _ _ (.ok ⟨_,⟨_,_,_,some ((6*e.bytes-2*e.bytes)/e.bytes)⟩,_⟩,_) at done
    rw [units] at done
    exact done
  | true =>
    exact .success rfl (.auto (by change (!tracks f) = false;rw [setting];rfl) fits)

theorem length (e : Element) (f : Factory) : (dst e f).length = some 4 := by
  have live : (dst e f).view.Fits (6*e.bytes) := by
    unfold dst
    cases setting : tracks f with
    | false =>
      apply (TypedArrays.fixed_iff (count:=4) rfl).mpr
      change 2*e.bytes+4*e.bytes ≤ 6*e.bytes
      rw [← Nat.add_mul]
      exact Nat.le_refl _
    | true =>
      apply (TypedArrays.tracking_iff rfl).mpr
      exact Nat.mul_le_mul_right e.bytes (by decide : 2 ≤ 6)
  have done : (dst e f).length =
      some ((if tracks f then none else some 4).getD ((6*e.bytes-2*e.bytes)/e.bytes)) :=
    TypedArrays.live_length live
  rw [done,units];cases tracks f <;> rfl

def box := ({} : Object).put symbol (.fresh (.object customId))
def start := TypedSpecies.initial.setNode 3 box
def chosen := start.setNode 0 (({prototype:=some 1} : Object).put ctorKey (.fresh (.object 3)))

theorem selectionOrder :
    Objects.Set call start 0 ctorKey (.object 3) (.object 0) 4 (.normal true,chosen) ∧
    Selected selection chosen 0 (.normal customId,chosen) :=
  ⟨set_iff.mpr rfl,SpeciesConstructor.run_iff.mp rfl⟩
end JsProof.Test262.TypedSliceAlias
