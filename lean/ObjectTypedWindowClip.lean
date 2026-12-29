import ObjectTypedWindowBytes

/-!
ECMA-262 2025 §23.2.3.27. A fresh same-kind slice allocates the
original count. On revalidation it copies only complete elements
through the clipped end. All untouched destination bytes remain zero.
This theorem assumes the fresh block is disjoint from the source.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
namespace JsProof.Objects.TypedArrays.Window

open Transfer (lane)
open DataViews (Bytes pack pack_congr pack_zero zeros)

def cleared (dest : ObjectId) (h : Bytes) : Bytes :=
  fun block i => if block = dest then 0 else h block i

def Span.clipped (a : Span) (count : Nat) : Span := {a with finish:=min a.finish count}

theorem Span.clipped_count (a : Span) (n : Nat) :
    (a.clipped n).count ≤ a.count := Nat.sub_le_sub_right (Nat.min_le_left _ _) _

def cloneFresh (w r : Witness) (a : Span) (n : Nat) (h : Bytes) :=
  clone w r (a.clipped n) (cleared r.view.buffer h)

structure FreshCopy (w r : Witness) (a : Span) (n : Nat) (h t : Bytes) : Prop where
  zeroStart : r.view.offset = 0
  size : r.length = some a.count
  copied : Copied w r (a.clipped n) (cleared r.view.buffer h) t

variable {w r : Witness} {a : Span} {h t : Bytes} {n i : Nat}

theorem FreshCopy.preserves (run : FreshCopy w r a n h t) (i : Nat) :
    t w.view.buffer i = h w.view.buffer i := by
  rw [run.copied.preserves,cleared,ite_eq_right run.copied.apart]

theorem FreshCopy.bits (run : FreshCopy w r a n h t) (le : Bool)
    (hit : i < (a.clipped n).count) :
    (lane r.view le i).read t = (lane w.view le (a.first+i)).read h := by
  rw [run.copied.bits hit]
  unfold DataViews.Span.read lane
  dsimp only [Span.clipped]
  apply pack_congr
  intro j _
  rw [cleared,ite_eq_right run.copied.apart]

theorem FreshCopy.suffix (run : FreshCopy w r a n h t) (le : Bool)
    (miss : (a.clipped n).count ≤ i) :
    (lane r.view le i).read t = 0 := by
  have start : (Transfer.position r.view 0).start = 0 := by
    rw [Transfer.position]
    dsimp only
    rw [run.zeroStart,Nat.zero_mul,Nat.zero_add]
  have base : (a.clipped n).count * w.view.element.bytes ≤ i*r.view.element.bytes := by
    rw [run.copied.same]
    exact Nat.mul_le_mul_right _ miss
  unfold DataViews.Span.read lane
  dsimp only
  rw [run.zeroStart,Nat.zero_add]
  refine Eq.trans ?_ (pack_zero (bytes:=zeros) (buffer:=0) (fun _ => rfl) le
    (i*r.view.element.bytes) r.view.element.bytes)
  apply pack_congr
  intro j _
  rw [run.copied.moved.outside (.inr (.inr (by
    rw [start,Nat.zero_add]
    exact Nat.le_trans base (Nat.le_add_right _ _))))]
  rw [cleared,ite_eq_left rfl]
  rfl

theorem FreshCopy.read (run : FreshCopy w r a n h t) (le : Bool) :
    (lane r.view le i).read t =
      if i < (a.clipped n).count then (lane w.view le (a.first+i)).read h else 0 := by
  split
  · exact run.bits le (by assumption)
  · exact run.suffix le (Nat.le_of_not_lt (by assumption))

end JsProof.Objects.TypedArrays.Window
