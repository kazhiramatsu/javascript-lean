import Test262TypedSortAdjustSchedule
import Test262TypedArrayWriteSet
import Test262TypedSpan

/-!
Successful in-range writes use the shared byte-level SetRead semantics.
For out-of-range suffixes use the actual same-receiver indexed Set on
the post-resize state. It still coerces the primitive element and reports
success without any mutation, even for a wholly out-of-bounds view.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSortAdjust
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open IteratorResize (Buffer Region Image owner extent)
open IteratorResize.Read (nat width)
open KeyedTable.Read (take Reader Atom)
open ByteConversions (Column)
open IteratorResizeEdit (pack unpackCells transfer Packet)
open TypedArrayResize (format)
open TypedSortResize (full writes numbers observes)
open IteratorResizeCallback (emitted cells)
open Resizable (Block)
open TypedArrays.NatSort (scalar datum sign)
open TypedArrays.Order (Allowed Query)
variable {b d : Block} {e : Element} {le : Bool} {s t : Buffer} {r : Region}

def Skipped (r : Region) (e : Element) (le : Bool) (b : Block) (i x : Nat) :=
  ∀ (S : Type) (hook : TypedArrayWrite.Primitive S) (fn : Calls S) (h : Heap S),
    let state : TypedArrayWrite.State S := ⟨.live b.size,b.data,h⟩
    TypedArrayWrite.setIndexed hook fn ⟨owner,r.view e,le⟩ state
      (Assign.indexKey i) (emitted (format e).big x) (.object owner) =
        some (.normal true,state)

theorem ignored {i x : Nat} (image : Image e le s b) (index : i < 10)
    (miss : cells r s ≤ i) : Skipped r e le b i x := by
  have absent := TypedSpan.absent (a:=⟨r.record e b,le,b.data⟩) index
    (show ¬ i < (r.record e b).length.getD 0 by
      rw [IteratorResize.measured image];exact Nat.not_lt.mpr miss)
  intro S hook fn h
  refine TypedArrayWrite.indexed_iff.mpr ⟨_,(TypedSearch.key_proof index).canonical,.same rfl ?_⟩
  refine TypedArrayWrite.after_conversion (d:=ForOf.Resize.scalar e x) ?_ ?_
  · refine .scalar (d:=ForOf.Resize.scalar e x) rfl ?_
    cases e <;> rfl
  · exact TypedArrayIndex.absent_iff.mp absent

inductive Skips (r : Region) (e : Element) (le : Bool) (b : Block) : Nat → Packet → Prop where
  | done : Skips r e le b i []
  | next : Skipped r e le b i x → Skips r e le b (i+1) xs → Skips r e le b i (x::xs)

theorem skips {i : Nat} {xs : Packet} (image : Image e le s b) (miss : cells r s ≤ i)
    (bound : i + xs.length ≤ 10) : Skips r e le b i xs := by
  induction xs generalizing i with
  | nil => exact .done
  | cons x xs ih =>
    have next : i+1+xs.length ≤ 10 := by
      rw [Nat.add_assoc,Nat.add_comm 1 xs.length];exact bound
    exact .next (ignored image (Nat.le_trans (Nat.le_add_right _ _) next) miss)
      (ih (Nat.le.step miss) next)

structure Returned (r : Region) (e : Element) (le : Bool) (s : Buffer) (b : Block)
    (xs : Packet) (t : Buffer) (d : Block) : Prop where
  effect : ∃ ys zs, xs = ys ++ zs ∧ TypedSortResize.Writes r e le 0 ys s b t d ∧
    Skips r e le d ys.length zs
  image : Image e le t d

theorem growing (track : Bool) (image : Image e le (initial.after 6) b) :
    ∃ t d, Returned (target track) e le (initial.after 6) b rising t d ∧
      numbers t = data (rising ++ [0,0]) := by
  have written : writes (target track) (initial.after 6) 0 rising =
      some (IteratorStable.setCell (IteratorStable.setCell
        (IteratorStable.setCell (IteratorStable.setCell (initial.after 6) 0 7) 1 8) 2 9) 3 10) := by
    cases track <;> rfl
  obtain ⟨d,done,after⟩ := TypedSortResize.put image written
  exact ⟨_,d,⟨⟨rising,[],rfl,done,.done⟩,after⟩,rfl⟩

theorem fixed (image : Image e le (initial.after 2) b) {xs : Packet}
    (perm : xs.Perm source) :
    Returned (target false) e le (initial.after 2) b xs (initial.after 2) b ∧
      numbers (initial.after 2) = data [10,9] := by
  refine ⟨⟨⟨[],xs,rfl,.done,skips image (Nat.zero_le _) ?_⟩,image⟩,rfl⟩
  rw [perm.length_eq];decide

theorem tracking (image : Image e le (initial.after 2) b) {x y : Nat} {zs : Packet}
    (perm : (x::y::zs).Perm source) :
    ∃ t d, Returned full e le (initial.after 2) b (x::y::zs) t d ∧
      numbers t = data [x,y] := by
  have first : x < 21 := Nat.lt_trans (small (perm.mem_iff.mp (.head _))) (by decide)
  have second : y < 21 := Nat.lt_trans (small (perm.mem_iff.mp (.tail _ (.head _)))) (by decide)
  let s := initial.after 2
  let u := IteratorStable.setCell s 0 x
  let t := IteratorStable.setCell u 1 y
  have w₁ : TypedRABBatch.write full s 0 x = some u := by
    rw [TypedRABBatch.write,decide_eq_true (show 0 < cells full s ∧ x < 21 from
      ⟨show 0 < 2 by decide,first⟩)];rfl
  have w₂ : TypedRABBatch.write full u 1 y = some t := by
    rw [TypedRABBatch.write,decide_eq_true (show 1 < cells full u ∧ y < 21 from
      ⟨show 1 < 2 by decide,second⟩)];rfl
  have written : writes full s 0 [x,y] = some t := by
    rw [writes,w₁]
    change writes full u 1 [y] = _
    rw [writes,w₂];rfl
  obtain ⟨d,done,after⟩ := TypedSortResize.put image written
  refine ⟨t,d,⟨⟨[x,y],zs,rfl,done,
    skips after (show cells full t ≤ 2 from Nat.le_refl 2) ?_⟩,after⟩,rfl⟩
  rw [Nat.add_comm]
  have size : zs.length + 2 = 4 := perm.length_eq
  change zs.length + 2 ≤ 10
  rw [size];decide
end JsProof.Test262.TypedSortAdjust
