import Test262TypedTrackingView

/-!
List observations justified by the actual bytes. The prefix theorem also
works when the buffer shrinks to zero and grows again. In that case all
cells visible after regrowth are initialized from zero bytes.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedTracking
open Values Objects
open TypedArrays (Element Witness)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open TypedArrayStates (Layout targetId bufferId target)
open TypedArrayResize (format codec)
open DataViews (Bytes History Encoding Update Admits replay zeros pack pack_zero pack_congr)
open Resizable (Block Resize resized)
open TypedWith (Image)

def pad (z : Datum) : Nat → Column → Column
  | 0,_ => []
  | n+1,[] => z :: pad z n []
  | n+1,x::xs => x :: pad z n xs

theorem count (z : Datum) (n : Nat) (xs : Column) : (pad z n xs).length = n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih => cases xs <;> rw [pad,List.length_cons,ih]

variable {z x : Datum} {n m r i : Nat} {xs : Column}

theorem padded (hit : atIndex (pad z n xs) i = some x) :
    atIndex xs i = some x ∨ xs.length ≤ i ∧ x = z := by
  induction n generalizing xs i with
  | zero => cases hit
  | succ _ ih =>
    cases xs with
    | nil =>
      cases i with
      | zero => cases hit;exact .inr ⟨Nat.le_refl _,rfl⟩
      | succ i =>
        rcases ih (xs:=[]) (i:=i) hit with bad | same
        · cases bad
        · exact .inr ⟨Nat.zero_le _,same.2⟩
    | cons a as =>
      cases i with
      | zero => exact .inl hit
      | succ i =>
        rcases ih (xs:=as) (i:=i) hit with some | later
        · exact .inl some
        · exact .inr ⟨Nat.succ_le_succ later.1,later.2⟩

structure Seen (e : Element) (n : Nat) (le : Bool) (h : Bytes) (xs : Column) : Prop where
  length : xs.length = n
  value : ∀ i x, atIndex xs i = some x → (snap e n le h).value i = .primitive x

variable {e : Element} {le : Bool} {h : Bytes} {b : Block}

theorem Seen.view (ok : Seen e n le h xs) (small : n ≤ 10) : Image (snap e n le h) xs := by
  have length : (witness e n).length = some xs.length := (sized e n).trans (congrArg some ok.length.symm)
  have bound := Nat.le_trans (Nat.le_of_eq ok.length) small
  exact ⟨length,TypedSpan.indexed length bound ok.value⟩

theorem Seen.resize (ok : Seen e n le h xs)
    (step : Resize bufferId (block e n m h) (r*e.bytes) true (true,b)) :
    Seen e r le b.data (pad (zero e) r xs) := by
  refine ⟨count _ _ _,fun i x hit => ?_⟩
  have post := TypedArrayIndex.in_range.mp ⟨x,hit⟩
  rw [count] at post
  rcases padded hit with source | ⟨late,rfl⟩
  · have pre := TypedArrayIndex.in_range.mp ⟨_,source⟩
    rw [ok.length] at pre
    exact (prefix_cell step pre post).trans (ok.value _ _ source)
  · rw [ok.length] at late
    exact new_cell step late post

theorem fresh (e : Element) (n : Nat) (le : Bool) :
    Seen e n le zeros (pad (zero e) n []) := by
  refine ⟨count _ _ _,fun i x hit => ?_⟩
  rcases padded hit with bad | ⟨_,rfl⟩
  · cases bad
  · exact blank e n le i

theorem regrow (ok : Seen e n le h xs)
    (shrink : Resize bufferId (block e n m h) 0 true (true,b)) {c : Block}
    (grow : Resize bufferId (block e 0 m b.data) (r*e.bytes) true (true,c)) :
    Seen e r le c.data (pad (zero e) r []) := by
  have t : Resize bufferId (block e n m h) (0*e.bytes) true (true,b) := by
    rw [Nat.zero_mul];exact shrink
  exact (ok.resize t).resize grow
end JsProof.Test262.TypedTracking
