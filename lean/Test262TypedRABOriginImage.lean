import Test262TypedRABOriginConvert
import Test262IteratorResizeEditCompact
import Test262TypedSearchKey

/-!
Bridge a resized backing image to the view's byte offset. Unpack
the checks on finite value lists into pointwise claims about every
live index, including integer-indexed Get and BigInt-to-Number reads.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRABOrigin
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayResize (format)
open TypedArrays.Species (big)
open ForOf.Resize (scalar conversion)
open TypedCtorCopy (readAt)
open TypedArrays.Transfer (lane Copied)
open DataViews (Bytes Stores)

open Resizable (Block)
open IteratorResize (Region Buffer Image Name)
open IteratorResizeEdit (Packet pack)
open ForOf.Resize (load observed number_of_scalar)

def column (r : Region) (s : Buffer) : Cells := fun i => s.cell (r.offset+i)

def below (xs : Cells) : Nat → Bool
  | 0 => true
  | i+1 => decide (xs i < 21) && below xs i

def values (xs : Cells) (n : Nat) := pack ⟨n,xs⟩

variable {e : Element} {s : Buffer} {b : Block} {le : Bool} {r : Region}
  {h : Bytes} {xs : Cells} {i n : Nat} {w : Witness} {ys : Packet}

theorem bounded (ok : below xs n = true) (inside : i < n) : xs i < 21 := by
  induction n with
  | zero => cases inside
  | succ n ih =>
    obtain ⟨last,rest⟩ := Bool.and_eq_true_iff.mp ok
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ inside) with rfl | lt
    · exact of_decide_eq_true last
    · exact ih rest lt

theorem region_read (r : Region) (s : Buffer) (e : Element) (le : Bool)
    (b : Block) (i : Nat) (_ : Image e le s b) :
    readAt (r.record e b) le i b.data = load e le (r.offset+i) b := by
  change (format e).decode (DataViews.pack (b.data 0) le (r.offset*e.bytes+i*e.bytes) e.bytes) =
    (format e).decode (DataViews.pack (b.data 0) le ((r.offset+i)*e.bytes) e.bytes)
  rw [Nat.add_mul]

theorem sampled (image : Image e le s b) (valid : r.length s.size = some n)
    (small : below (column r s) n = true) :
    Sampled (r.record e b) le b.data (column r s) 0 n := by
  intro j _ lt
  rw [Nat.zero_add] at lt
  refine ⟨bounded small lt,?_⟩
  rw [region_read r s e le b j image]
  exact image.atIndex _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left lt r.offset)
    (IteratorResize.room valid))

def Indexed (w : Witness) (le : Bool) (h : Bytes) (i x : Nat) :=
  ∀ (S : Type) (call : Calls S) (heap : Heap S) (fuel : Nat),
    TypedArrayIndex.fetch call ⟨w,le,h⟩ heap (Assign.indexKey i) (.object w.id) fuel =
      some (.normal (.primitive (scalar w.view.element x)),heap)

structure Compared (w : Witness) (le : Bool) (h : Bytes) (n : Nat)
    (xs : Cells) (ys : Packet) : Prop where
  size : w.length = some n
  element : ∀ i, i < n → Indexed w le h i (xs i)
  converted : ∀ i, i < n → observed (readAt w le i h) = some (.ofNat (xs i))
  copied : values xs n = ys
  length : ys.length = n
  matchesAt : ∀ i, i < n → IteratorResizeEdit.cell ys i = xs i

theorem compared (valid : w.length = some n) (bound : n ≤ 10)
    (reads : ∀ i, i < n → readAt w le i h = .primitive (scalar w.view.element (xs i)))
    (same : values xs n = ys) :
    Compared w le h n xs ys := by
  subst ys
  refine ⟨valid,?_,?_,rfl,IteratorResizeEdit.width ⟨n,xs⟩ 0 n,?_⟩
  · intro i hit S call heap fuel
    have key := TypedSearch.key_proof (Nat.lt_of_lt_of_le hit bound)
    have got := (TypedArrayIndex.present (a:=⟨w,le,h⟩) key.canonical
      (key.valid _ _ valid hit) heap fuel).2.2 call (.object w.id)
    exact got.trans (congrArg (fun x => some (Objects.Completion.normal x,heap)) (reads i hit))
  · intro i hit;rw [reads i hit,number_of_scalar]
  · intro i hit
    have read := IteratorResizeEdit.shifted ⟨n,xs⟩ 0 hit
    rw [Nat.zero_add] at read
    exact read
end JsProof.Test262.TypedRABOrigin
