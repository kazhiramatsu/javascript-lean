import Test262TypedSortResizeFlow
import Test262ArraySortDeletePlan

/-!
A real 256-byte maximum is maintained through the entire loop.
The existing eight-cell codec lemma receives an image with the same
live size and bytes, differing only in its private capacity bound.
Storage for the second view is the storage left by the first.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortDelete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Fixed SetRead)
open TypedArrayResize (format)
open DataViews (Bytes zeros)
open Resizable (Block Resize resized)
open IteratorResize (Buffer Image owner extent span)
open IteratorResizeEdit (unpackCells memory)
open TypedSortResize (full writes Writes numbers)
open IteratorResizeCallback (cells)
open ForOf.Resize (scalar conversion load)
open Assign (indexKey lengthKey)
open ArraySortPair (data)
open TypedArrays.Order (Query)
namespace View
set_option exponentiation.threshold 4096

def before := unpackCells [2,1]
def after := before.after 4
def active (e : Element) (b : Block) : Block := ⟨b.size,8*e.bytes,b.data⟩
def actual (b : Block) : Block := ⟨b.size,256,b.data⟩

structure Current (e : Element) (le : Bool) (s : Buffer) (b : Block) : Prop where
  maximum : b.maximum = 256
  bytes : Image e le s (active e b)

variable {e : Element} {le : Bool} {s : Buffer} {b : Block} {i x : Nat}

theorem restore (ok : Image e le s b) : active e (actual b) = b := by
  cases b with
  | mk n m bytes =>
    have eq : m = 8*e.bytes := ok.max
    subst m
    rfl

theorem fits (e : Element) : 4*e.bytes ≤ 256 := by cases e <;> decide

theorem grow (ok : Current e le s b) :
    Resize 0 b (4*e.bytes) true (true,resized 0 b (4*e.bytes)) ∧
    Current e le (s.after 4) (resized 0 b (4*e.bytes)) := by
  have bound : 4*e.bytes ≤ b.maximum := by rw [ok.maximum];exact fits _
  obtain ⟨d,change,image⟩ := ok.bytes.change (n:=4) (by decide)
  cases change with
  | transferred => exact ⟨.transferred bound,ok.maximum,image⟩

def Seed (e : Element) (le : Bool) (h k : Bytes) :=
  ∃ t, SetRead (span e 2) (format e) le 0 (conversion e 2) (.primitive (scalar e 2)) h t ∧
    SetRead (span e 2) (format e) le 1 (conversion e 1) (.primitive (scalar e 1)) t k

theorem single (e : Element) (le : Bool) (h : Bytes) (lt : i < 2) (small : x < 11) :
    ∃ k, SetRead (span e 2) (format e) le i (conversion e x)
      (.primitive (scalar e x)) h k := by
  obtain ⟨_,_,encode,decode⟩ := IteratorResize.small e small
  exact (span e 2).setRead le (TypedArrayResize.codec e).1 lt encode decode h

theorem overwritten (e : Element) (le : Bool) (h : Bytes) :
    ∃ k, Seed e le h k ∧ Current e le before ⟨2*e.bytes,256,k⟩ := by
  obtain ⟨t,x⟩ := single (i:=0) (x:=2) e le h (by decide) (by decide)
  obtain ⟨k,y⟩ := single (i:=1) (x:=1) e le t (by decide) (by decide)
  refine ⟨k,⟨t,x,y⟩,rfl,by decide,rfl,rfl,?_⟩
  intro j inside
  change j < 2 at inside
  cases j with
  | zero =>
    have first := x.observed
    rw [Fixed.get,ite_eq_left (show 0 < (span e 2).count from (by decide : 0 < 2))] at first
    obtain ⟨_,_,_,write,_⟩ := y.effect
    have unchanged := write.framed (ForOf.Typed.apart (span e 2) le (by decide : 1 ≠ 0))
    rw [← unchanged] at first
    exact first
  | succ j =>
    cases j with
    | zero =>
      have value := y.observed
      rw [Fixed.get,ite_eq_left (show 1 < (span e 2).count from (by decide : 1 < 2))] at value
      exact value
    | succ j => exact False.elim (Nat.not_lt_of_le (Nat.le_add_left 2 j) inside)

end View
end JsProof.Test262.ArraySortDelete
