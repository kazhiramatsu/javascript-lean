import ObjectTypedWindowBounds
import ObjectTypedRangeBytes

/-!
A same-kind slice copies in increasing address order from the
current store. Distinct backing blocks make the source stable.
A native subarray reads the same storage at a shifted byte offset.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 10000
namespace JsProof.Objects.TypedArrays.Window
open Values

open Outcome (after Follows after_iff)
open ArraySearch (truncate)
open ArrayEdit (relative)
open Ranges (Ops endAt)
open Species (Arguments)

open Ranges (ascending)
open Transfer (Octets Moved position lane)
open DataViews (Bytes)
variable {src dst : Octets} {h t : Bytes} {w r : Witness} {i n : Nat} {a : Span}

theorem ascending_moved (apart : src.block ≠ dst.block) (n : Nat) (h : Bytes) :
    Moved src dst h n (ascending src dst h n) := by
  induction n with
  | zero => exact .done
  | succ n ih =>
    refine Moved.next ih ?_
    rw [Transfer.frozen,ite_eq_right apart]
    rfl

def clone (w r : Witness) (a : Span) (h : Bytes) :=
  ascending (position w.view a.first) (position r.view 0) h (a.count*w.view.element.bytes)

structure Copied (w r : Witness) (a : Span) (h t : Bytes) : Prop where
  apart : w.view.buffer ≠ r.view.buffer
  same : r.view.element = w.view.element
  executed : t = clone w r a h

theorem Copied.moved (done : Copied w r a h t) :
    Moved (position w.view a.first) (position r.view 0) h (a.count*w.view.element.bytes) t := by
  rw [done.executed]
  exact ascending_moved done.apart _ _

theorem Copied.preserves (done : Copied w r a h t) (i : Nat) :
    t w.view.buffer i = h w.view.buffer i := done.moved.outside (.inl done.apart)

theorem Copied.bits (done : Copied w r a h t) (hit : i < a.count) (le : Bool) :
    (lane r.view le i).read t = (lane w.view le (a.first+i)).read h := by
  have bound : i*w.view.element.bytes + w.view.element.bytes ≤ a.count*w.view.element.bytes := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hit
  have raw := done.moved.word le bound
  unfold position at raw
  dsimp only at raw
  rw [Nat.zero_mul,Nat.add_zero] at raw
  unfold lane DataViews.Span.read
  dsimp only
  rw [done.same,Nat.add_mul,← Nat.add_assoc]
  exact raw

theorem aliased (a : Span) (w : Witness) (id : ObjectId) (le : Bool) (i : Nat) (h : Bytes) :
    (lane (a.alias w id).view le i).read h = (lane w.view le (a.first+i)).read h := by
  unfold lane DataViews.Span.read Span.alias Span.view Span.offset
  dsimp only
  rw [Nat.add_mul,← Nat.add_assoc]

theorem convert_fixed {S : Type} (ops : Ops S) {v u : View} (fixed : v.fixed = u.fixed)
    (q : Request) (n : Nat) (h : Heap S) :
    convert ops v q n h = convert ops u q n h := by
  cases v;cases u
  dsimp only at fixed
  cases fixed
  rfl

end JsProof.Objects.TypedArrays.Window
