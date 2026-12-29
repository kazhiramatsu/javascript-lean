import Test262TypedRABZeroPlan
import Test262TypedSliceCastDelivery
import ObjectTypedWindowClip

/-!
The result length is fixed by allocation even if no bytes are moved.
Prove equality to a second freshly allocated typed array through the
ordinary numeric index reads of both arrays. Match both the byte loop
and the different-element-kind loop on their zero-iteration cases.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABZero
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedSpecies (Memory resultId outputBuffer selection)
open TypedSpeciesDefault (fresh fresh_length)
open TypedArrayFamily (Family)
open TypedArrays.Species (big)
open DataViews (Bytes zeros)
open Resizable (Block Resize resized)
open TypedArrays.Window (Span Transfer Invoked)
open TypedArrayResize (format)
open TypedArrays.Window (Copied cleared)
open TypedArrayIndex (Snapshot)
open ForOf.Resize (scalar)
open TypedArrayInstances (Created initial allocate)

def reference (k : Element) (n : Nat) : Witness :=
  ⟨17,⟨k,18,0,some n⟩,.live (n*k.bytes)⟩

def output (h : Bytes) := cleared outputBuffer h
def compared (h : Bytes) := cleared 18 (output h)

theorem size (k : Element) (n : Nat) : (reference k n).length = some n :=
  TypedArrays.live_length (TypedArrays.fixed_iff (count:=n) (v:=(reference k n).view)
    rfl |>.mpr (Nat.le_of_eq (Nat.zero_add _)))

theorem repeated {n j : Nat} {x y : Datum}
    (found : ByteConversions.atIndex (List.replicate n x) j = some y) : y = x := by
  induction n generalizing j with
  | zero => cases found
  | succ n ih =>
    rw [List.replicate_succ] at found
    cases j with
    | zero => cases found;rfl
    | succ j => exact ih found

def zeroes (k : Element) (n : Nat) := List.replicate n (scalar k 0)

theorem zeroReads {w : Witness} {n : Nat} {h : Bytes} (le : Bool) (small : n ≤ 10)
    (length : w.length = some n) (zero : ∀ i, h w.view.buffer i = 0) :
    TypedSpan.Indexed w le h (zeroes w.view.element n) := by
  apply TypedSpan.indexed
  · rw [zeroes,List.length_replicate,length]
  · rw [zeroes,List.length_replicate]
    exact small
  · intro i x found
    rw [repeated found]
    have actual : ((Snapshot.mk w le h).span i).read h = 0 := DataViews.pack_zero zero le _ _
    change (format w.view.element).decode _ = _
    rw [actual]
    exact ForOf.Resize.zero _

def NoTransfer (e k : Element) (n i : Nat) (le : Bool) (h : Bytes) :=
  if n-i = 0 then moved e k n i = .empty (fresh k (n-i))
  else
    moved e k n i = .copy (fresh k (n-i)) (source e 0) i 0 ∧
    if k = e then
      Copied (source e 0) (fresh k (n-i)) ((span n i).clipped 0) (output h) (output h)
    else TypedSliceCast.Cycle (source e 0) (fresh k (n-i)) le 0 [] (output h) (output h)

theorem idle (e k : Element) (n i : Nat) (le : Bool) (h : Bytes) :
    NoTransfer e k n i le h := by
  unfold NoTransfer moved
  by_cases empty : n-i = 0
  · rw [ite_eq_left empty,ite_eq_left empty]
  rw [ite_eq_right empty,ite_eq_right empty]
  refine ⟨rfl,?_⟩
  split
  · next same =>
      refine ⟨show TypedSpecies.sourceBuffer ≠ outputBuffer by decide,same,?_⟩
      have zero : ((span n i).clipped 0).count = 0 := by
        rw [Span.count,Span.clipped]
        dsimp only
        rw [Nat.min_zero,Nat.zero_sub]
      rw [TypedArrays.Window.clone,zero,Nat.zero_mul]
      rfl
  · exact .nil

structure Equal (k : Element) (n : Nat) (le : Bool) (h : Bytes) : Prop where
  result : Created k n initial
  expected : Created k n (initial.withArray k n)
  separate : (fresh k n).id ≠ (reference k n).id ∧
    (fresh k n).view.buffer ≠ (reference k n).view.buffer
  lengths : (fresh k n).length = some n ∧ (reference k n).length = some n
  seen : TypedSpan.Indexed (fresh k n) le (compared h) (zeroes k n)
  asserted : TypedSpan.Indexed (reference k n) le (compared h) (zeroes k n)

theorem equal {n : Nat} (small : n ≤ 10) (k : Element) (le : Bool) (h : Bytes) :
    Equal k n le h := by
  have one : Created k n initial := allocate k n (Nat.le_refl _)
  have room := Nat.le_trans (Nat.le_of_lt one.distinct.2.1) (Nat.le_of_lt one.distinct.2.2)
  exact ⟨one,allocate k n room,⟨show resultId ≠ 17 by decide,show outputBuffer ≠ 18 by decide⟩,⟨fresh_length k _,size k _⟩,
    zeroReads le small (fresh_length k _) (fun _ => rfl),
    zeroReads le small (size k _) (fun _ => rfl)⟩
end JsProof.Test262.TypedRABZero
