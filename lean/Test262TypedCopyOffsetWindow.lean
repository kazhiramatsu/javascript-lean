import Test262TypedCopyOffsetRead
import Test262TypedGetterObserve
import Test262TypedRangeObserve
import ObjectTypedWindowBounds
import ObjectTypedRegion
import Test262TypedStaticStore

/-!
ECMA-262 (2025) §§23.2.3.2 and 23.2.5.1.3. The caller supplies
the first instance's buffer and one element width. Automatic length
is inherited precisely for a non-fixed backing store. The second
receiver is fresh but the buffer is shared.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCopyOffset
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Window (Span Bound)
open TypedArrays.Ranges (Request Plan prepare copy live Changed Runs)
open ArrayRange (Copy)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories tracks)
open TypedArrayStates (Layout bufferId targetId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)

open TypedStaticStore (record layout)
open TypedArrays.Region (Input Constructed)

open TypedSetCopy (Contents)
open TypedRange (Indexed coordinates machine start operations ordinary)

def cut (n : Nat) (f : Factory) : Span := ⟨1,n,tracks f⟩

def second (n : Nat) (e : Element) (f : Factory) :=
  (cut n f).alias (record n e f) (targetId+1)

def arguments (n : Nat) (e : Element) (f : Factory) : Input Unit :=
  ⟨e,bufferId,!(tracks f),fun h => (.ok e.bytes,h),none,fun _ => .live (n*e.bytes)⟩

theorem construct {n : Nat} (inside : 1 ≤ n) (e : Element) (f : Factory) :
    Constructed (arguments n e f) (targetId+1) () (.ok (second n e f),()) := by
  have fits : e.bytes ≤ n * e.bytes := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right e.bytes inside
  have start : (cut n f).offset (record n e f).view = e.bytes := by
    change 0+1*e.bytes = _
    rw [Nat.zero_add,Nat.one_mul]
  unfold second Span.alias Span.view
  rw [start]
  refine .aligned rfl (Nat.mod_self _) (.omitted rfl (.success rfl ?_))
  change TypedArrays.Region.Extent e (!(tracks f)) e.bytes (n*e.bytes) none
    (.ok (if tracks f then none else some (n-1)))
  cases tracks f with
  | false =>
    have sub : (n-1)*e.bytes = n*e.bytes-e.bytes := by rw [Nat.sub_mul,Nat.one_mul]
    have size : (n*e.bytes - e.bytes)/e.bytes = n-1 := by
      rw [← sub,Nat.mul_div_cancel _ e.positive]
    rw [← size]
    exact .implicit rfl (Nat.mul_mod_left n e.bytes) fits
  | true => exact .auto rfl fits

theorem count {n : Nat} (inside : 1 ≤ n) (e : Element) (f : Factory) :
    (second n e f).length = some (n-1) := by
  have bounds : Bound (cut n f) n := ⟨inside,Nat.le_refl _,fun _ => rfl⟩
  apply bounds.alias_length (w:=record n e f)
  change TypedArrays.Capacity.live (n*e.bytes) = .live (0+n*e.bytes)
  rw [Nat.zero_add]

structure Created (n : Nat) (e : Element) (f : Factory) : Prop where
  buffer : TypedGetter.Via n e f .buffer (.object bufferId)
  width : TypedGetter.Width e
  converted : TypedGetter.Exact e.bytes
  built : Constructed (arguments n e f) (targetId+1) () (.ok (second n e f),())
  size : (second n e f).length = some (n-1)

theorem created {n : Nat} {f : Factory} {flags : Features}
    (inside : 1 ≤ n) (small : n ≤ 10) (e : Element) (visit : f ∈ factories .mutable flags) :
    Created n e f :=
  ⟨TypedGetter.via (Nat.le_trans small (by decide)) e visit .buffer,TypedGetter.width e,
   DataViews.index_natural (by cases e <;> decide),construct inside e f,count inside e f⟩
end JsProof.Test262.TypedCopyOffset
