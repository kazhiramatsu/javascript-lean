import Test262TypedGetterObserve
import ObjectTypedRegionLaws
import ObjectTypedConstruction

/-!
Implicit-length buffer views differ for fixed and resizable buffers.
InitializeTypedArrayFromTypedArray reads the source extent, preserves
the element kind and creates a fresh buffer with byte offset zero.
Only slot geometry is observed by this fragment.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedGetter
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness Capacity)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (Request Built Selection factories tracks)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayInstances (Getter)
open TypedArrayBrands (enter number string)
open KeyedTable.Read (take word datum text Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding family raises same finish nat)
open Assignments (ascii)

open TypedArrayFamily (address projection holder_node own_key)
open TypedArrayStates (inherited_getter)
open TypedArrayBrands (Observation)
open TypedArrays (live_iff live_length)

open TypedArrays.Region (Constructed)
open TypedArrays.Construction (Geometry Initialized)

def span (e : Element) (f : Factory) (n off : Nat) : Layout :=
  ⟨e,off*e.bytes,if tracks f then none else some (n-off)⟩

def arg (e : Element) (f : Factory) (n off : Nat) : TypedArrays.Region.Input Unit :=
  ⟨e,bufferId,!tracks f,
    fun h => (DataViews.toIndex (.ofNat (off*e.bytes)),h),none,fun _ => .live (n*e.bytes)⟩

def source (e : Element) (f : Factory) (n off : Nat) :=
  (span e f n off).record (.live (n*e.bytes))

theorem region {off n : Nat} (smallOff : Small off) (inside : off ≤ n)
    (e : Element) (f : Factory) :
    Constructed (arg e f n off) targetId () (.ok (source e f n off),()) := by
  have valid : (arg e f n off).offset () = (.ok (off*e.bytes),()) :=
    congrArg (fun z => (z,())) (exact_width smallOff e)
  have lower := Nat.mul_le_mul_right e.bytes inside
  refine .aligned valid (Nat.mul_mod_left _ _) (.omitted rfl ?_)
  unfold source Layout.record Layout.view span
  cases kind : tracks f with
  | true =>
    exact .success rfl (.auto (by change (!tracks f) = false;rw [kind];rfl) lower)
  | false =>
    have divide : (n*e.bytes - off*e.bytes) / e.bytes = n-off := by
      rw [← Nat.sub_mul,Nat.mul_div_cancel _ e.positive]
    change TypedArrays.Region.Checked _ _ _ _ _
      (.ok ⟨targetId,⟨e,bufferId,off*e.bytes,some (n-off)⟩,.live (n*e.bytes)⟩,())
    rw [← divide]
    exact .success rfl (.implicit (by change (!tracks f) = true;rw [kind];rfl)
      (Nat.mul_mod_left _ _) lower)

structure BufferView (n off : Nat) (e : Element) (f : Factory) : Prop where
  prepared : Built (.via n) e f
  explicitBuffer : f = .buffer ∨ tracks f = true
  formed : Constructed (arg e f n off) targetId () (.ok (source e f n off),())
  size : (source e f n off).length = some (n-off)
  read : ∀ g, Returned (span e f n off) (.live (n*e.bytes)) g (value (span e f n off) (n-off) g)

theorem bufferView {off n : Nat} {flags : Features} {f : Factory}
    (ok : Small n) (inside : off ≤ n) (e : Element)
    (member : f ∈ factories .buffers flags) : BufferView n off e f := by
  obtain ⟨mutable,buf⟩ := TypedArraySetup.selected_mutable member
  have existsIn : f ∈ factories .mutable flags :=
    List.mem_filter.mpr ⟨(List.mem_filter.mp member).1,
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true mutable,
        (Bool.or_eq_true _ _).mpr (.inl (decide_eq_true (.inl rfl)))⟩⟩
  have formed := region (off:=off) (Nat.le_trans inside ok) inside e f
  have fit : (span e f n off).view.Fits (n*e.bytes) := live_iff.mp formed.valid.bounded
  have len : (source e f n off).length = some (n-off) := by
    rw [source,Layout.record,live_length fit]
    change some ((if tracks f then none else some (n-off)).getD
      ((n*e.bytes - off*e.bytes)/e.bytes)) = _
    rw [← Nat.sub_mul,Nat.mul_div_cancel _ e.positive]
    cases tracks f <;> rfl
  exact ⟨(via ok e existsIn .length).1,buf rfl,formed,len,read_live fit len⟩

structure Copied (n off answer : Nat) (e : Element) (f : Factory) : Prop where
  fromView : BufferView n off e f
  shape : Initialized e (.copy (source e f n off)) ⟨none,n-off⟩
  fresh : (Geometry.witness ⟨none,n-off⟩ e (targetId+1)).view.buffer ≠
    (source e f n off).view.buffer
  read : Direct (n-off) e .byteOffset (number answer)

theorem copied {off n : Nat} {flags : Features} {f : Factory}
    (ok : Small n) (inside : off ≤ n) (e : Element)
    (member : f ∈ factories .buffers flags) : Copied n off 0 e f := by
  have ready := bufferView ok inside e member
  exact ⟨ready,.copied ready.size rfl,show targetId + 1 + 1 ≠ bufferId by decide,
    direct (n:=n-off) (Nat.le_trans (Nat.sub_le _ _) ok) e .byteOffset⟩
end JsProof.Test262.TypedGetter
