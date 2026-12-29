import Test262TypedRABSpanEffect
import Test262IteratorResizeSliceWrites
import ObjectTypedWindowClip

/-!
For every original span, copy the surviving prefix by raw octets. A
read after the copied prefix decodes the fresh zero bytes for Number
and BigInt element kinds.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABSlice
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrays.Window (Request Method Span Prepared)
open DataViews (Bytes zeros)
open Resizable (Block)
open TypedArrayResize (format)
open IteratorResize (Buffer Image Region owner extent)
open IteratorResizeCallback (State Memory cells normalize emitted)
open IteratorSearch (Edit start update argument)
open ArrayEdit (relative)
open ArraySearch (truncate)

open TypedArrays.Window (Refreshed FreshCopy cloneFresh)
open TypedArrays.Transfer (lane)
open TypedRABWindow (Choice Output Equal Compared)
open TypedSpeciesDefault (fresh fresh_length)
open TypedRABCallback (Creates creates choose validated)
open TypedRABSpan (Side Effect)
open IteratorResizeSlice (seed Stored)

def output (r : Region) (a : Span) (n : Nat) (e : Element) (b : Block) : Output :=
  let dst := fresh e a.count
  ⟨dst,none,cloneFresh (r.record e b) dst a n b.data⟩

def value (r : Region) (a : Span) (n : Nat) (s : Buffer) (i : Nat) :=
  if i < (a.clipped n).count then s.cell (r.offset+(a.first+i)) else 0

def matchesAt (r : Region) (a : Span) (n : Nat) (s : Buffer) (big : Bool) :
    Nat → List Datum → Bool
  | _,[] => true
  | i,d::ds =>
    decide (normalize (emitted big (value r a n s i)) = some d) &&
      matchesAt r a n s big (i+1) ds

theorem copy (r : Region) (a : Span) (n : Nat) (e : Element) (b : Block) :
    FreshCopy (r.record e b) (fresh e a.count) a n b.data (output r a n e b).data :=
  ⟨rfl,fresh_length e _,⟨(by decide : 0 ≠ TypedSpecies.outputBuffer),rfl,rfl⟩⟩

variable {r : Region} {s : Buffer} {e : Element} {le : Bool} {b : Block}
  {a : Span} {n i : Nat} {xs : List Datum}

theorem fetched (image : Image e le s b)
    (room : r.offset + (min a.finish n) ≤ s.size ∨ (a.clipped n).count = 0) :
    (output r a n e b).get le i =
      emitted (format e).big (value r a n s i) := by
  change (format e).decode ((lane (fresh e a.count).view le i).read (output r a n e b).data) = _
  rw [(copy r a n e b).read,value]
  by_cases hit : i < (a.clipped n).count
  · rw [ite_eq_left hit,ite_eq_left hit]
    have inside : a.first+i < min a.finish n := by
      rw [Nat.add_comm];exact Nat.add_lt_of_lt_sub hit
    have valid : r.offset+(a.first+i) < s.size := by
      cases room with
      | inl high => exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) high
      | inr empty => rw [empty] at hit;cases hit
    rw [show (r.record e b).view = r.view e from rfl,TypedRABWindow.projected_cell,image.atIndex _ valid]
    rfl
  · rw [ite_eq_right hit,ite_eq_right hit,ForOf.Resize.zero];rfl

theorem compared (image : Image e le s b)
    (room : r.offset + min a.finish n ≤ s.size ∨ (a.clipped n).count = 0)
    (len : i+xs.length = a.count)
    (ok : matchesAt r a n s (format e).big i xs = true) :
    Compared (output r a n e b) le i xs := by
  induction xs generalizing i with
  | nil => exact .done
  | cons d ds ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
    refine .next ?_ ?_ (ih ?_ tail)
    · change i < (fresh e a.count).length.getD 0
      rw [fresh_length,← len,List.length_cons]
      exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
    · rw [fetched image room];exact of_decide_eq_true head
    · rw [List.length_cons,Nat.add_comm ds.length,← Nat.add_assoc] at len
      exact len
end JsProof.Test262.TypedRABSlice
