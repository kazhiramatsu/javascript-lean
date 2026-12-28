import Test262TypedSetCopyRaw

/-!
Comparing a pair of fresh Uint8Array views on the post-copy blocks.
The argument holds for arbitrary underlying bytes, without choosing
a NaN encoding or even requiring canonical payloads.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSetCopy
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Update Encoding replay)
open TypedArrayIndex (Snapshot region successive)
open TypedColumn (Writes Normalized normalize lane)
open TypedStaticStore (record Valid)
open TypedArrays.Transfer (Present Runs Copied remote rawOps rawCopy)
open TypedArrays (View Capacity Slots Observe)
open TypedSetGate.Id (typedSrc)
open TypedSetGate (secondary)
open DataViews (Bytes)
open TypedArraySetup (Request)
open KeyedTable.Read (take word text datum Reader)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open Assignments (ascii)
open TypedArraySetup (tracks)
open TypedArrayStates (firstId secondId)

def byteView (id block size : Nat) (auto : Bool) : Witness :=
  ⟨id,⟨.uint8,block,0,if auto then none else some size⟩,.live size⟩

theorem byte_length (id block n : Nat) (auto : Bool) :
    (byteView id block n auto).length = some n := by
  cases auto
  · let v : View := ⟨.uint8,block,0,some n⟩
    have fit : v.Fits n := by
      apply (TypedArrays.fixed_iff (count:=n) rfl).mpr
      change 0+n*1 ≤ n
      rw [Nat.zero_add,Nat.mul_one];exact Nat.le_refl _
    exact TypedArrays.live_length (i:=id) fit
  · let v : View := ⟨.uint8,block,0,none⟩
    have endAt := TypedArrays.tracking_length (i:=id) (v:=v) rfl (Nat.zero_le n)
    change _ = some ((n-0)/1) at endAt
    rw [Nat.sub_zero,Nat.div_one] at endAt
    exact endAt

theorem byte_read {h : Bytes} {i a b : Nat} (first second n : Nat) (left right le : Bool)
    (same : h a i = h b i) :
    (Snapshot.mk (byteView first a n left) le h).value i =
    (Snapshot.mk (byteView second b n right) le h).value i := by
  change (TypedArrayResize.format .uint8).decode (DataViews.pack (h a) le (0 + i*1) 1) =
    (TypedArrayResize.format .uint8).decode (DataViews.pack (h b) le (0 + i*1) 1)
  rw [Nat.zero_add,Nat.mul_one]
  apply congrArg
  apply DataViews.pack_congr
  intro j less
  have zero : j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ less)
  rw [zero];exact same

def srcBytes (n : Nat) (e : Element) (f : Factory) :=
  byteView firstId secondary (n*e.bytes) (tracks f)

def dstBytes (n : Nat) (e : Element) :=
  byteView secondId bufferId (n*e.bytes) false

structure EqualBytes (n : Nat) (e : Element) (f : Factory) (t : Bytes) : Prop where
  left : (srcBytes n e f).length = some (n*e.bytes)
  right : (dstBytes n e).length = some (n*e.bytes)
  all : ∀ le i, i < n*e.bytes →
    (Snapshot.mk (srcBytes n e f) le t).value i = (Snapshot.mk (dstBytes n e) le t).value i

def source (n : Nat) (e : Element) (f : Factory) := fresh n e f
def destination (n : Nat) (e : Element) := record n e .passthrough

structure Payload (n : Nat) (e : Element) (f : Factory) : Prop where
  sourceBuilt : TypedArraySetup.Built (.via n) e f
  targetBuilt : TypedArraySetup.Built (.direct n) e .passthrough
  set : ∀ cap, TypedSetGate.Lookup (TypedStaticStore.layout n e .passthrough) cap
  live : Pair (source n e f) (destination n e) n n
  result : ∀ h : Bytes, ∃ t, EqualKind (source n e f) (destination n e) .undef 0 n n h t ∧
    EqualBytes n e f t

theorem direct {n : Nat} (e : Element) (small : n ≤ 4096) :
    TypedArraySetup.Built (.direct n) e .passthrough :=
  TypedArraySetup.built (q:=.direct n) (flags:=⟨false,false,false⟩)
    (Bool.and_eq_true_iff.mpr ⟨decide_eq_true small,rfl⟩) (.head _)

theorem payload {n : Nat} {f : Factory} {flags : Features}
    (small : n ≤ 4096) (e : Element) (selected : f ∈ factories .mutable flags) :
    Payload n e f := by
  have views : Pair (source n e f) (destination n e) n n := apart small small
  refine ⟨TypedArraySetup.built (TypedStaticStore.sized e small) selected,direct e small,
    fun _ => TypedSetGate.lookup _ _,views,?_⟩
  intro h
  refine ⟨_,copies_all views rfl h,byte_length ..,byte_length ..,?_⟩
  intro le i within
  have inside : i < (source n e f).byteLength := by
    rw [Witness.byteLength,views.source.size]
    exact within
  exact byte_read _ _ _ _ _ _ (byte_identity views rfl rfl rfl
    (show secondary ≠ bufferId by decide) h inside)
end JsProof.Test262.TypedSetCopy
