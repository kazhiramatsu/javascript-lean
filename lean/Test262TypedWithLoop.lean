import ObjectTypedWith
import Test262TypedSameType

/-!
An observation preserves the old iteration count. At the replacement
index no source Get occurs. Every other indexed Get is justified from
the post-conversion bytes. Each destination lane is encoded in order.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedWith
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedArrays.Replacement (Plan Checked plan)
open TypedColumn (normalize Writes Normalized)

open TypedSpeciesDefault (fresh)
open TypedSameType (Stored Independent)
open TypedSpan (Indexed)

def fetches (a : Snapshot) (i : Nat) (v : Datum) :=
  ∀ (S : Type) (call : Calls S) (h : Heap S) (fuel : Nat),
    TypedArrayIndex.fetch call a h (Assign.indexKey i) (.object a.record.id) fuel =
      some (.normal (.primitive v),h)

structure Image (a : Snapshot) (xs : Column) : Prop where
  size : a.record.length = some xs.length
  cells : Indexed a.record a.little a.bytes xs

def item (xs : Column) (i : Nat) : Datum := (atIndex xs i).getD .undef

theorem Image.read {a : Snapshot} {xs : Column} (ok : Image a xs)
    {i : Nat} (small : i < 10) : fetches a i (item xs i) := by
  unfold item
  cases cell : atIndex xs i with
  | some d => exact ok.cells i d cell
  | none =>
    have absent : ¬ i < a.record.length.getD 0 := by
      rw [ok.size]
      intro inside
      obtain ⟨d,here⟩ := TypedArrayIndex.in_range.mpr inside
      rw [here] at cell
      cases cell
    intro S call h fuel
    have key := (TypedSearch.key_proof small).canonical
    exact (TypedArrayIndex.missing key (TypedSpan.absent (a:=a) small absent) h fuel).2.2 call _

def input (xs : Column) (k : Nat) (v : Datum) (i : Nat) : Nat → Column
  | 0 => []
  | n+1 => (if i = k then v else item xs i) :: input xs k v (i+1) n

theorem input_length (xs : Column) (k : Nat) (v : Datum) (i n : Nat) :
    (input xs k v i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [input,List.length_cons,ih]

inductive Take (a : Snapshot) (k : Nat) (v : Datum) (i : Nat) : Datum → Prop where
  | replacement : i = k → Take a k v i v
  | original : i ≠ k → fetches a i x → Take a k v i x

inductive Loop (a : Snapshot) (dst : Witness) (le : Bool) (k : Nat) (v : Datum) :
    Nat → Nat → Column → History → History → Prop where
  | stop : Loop a dst le k v i 0 [] log log
  | next : Take a k v i x → Writes dst le i [x] [y] start mid →
      Loop a dst le k v (i+1) n ys mid last →
      Loop a dst le k v i (n+1) (y::ys) start last

variable {a : Snapshot} {dst : Witness} {le : Bool} {k i n : Nat} {v : Datum}
  {xs ys : Column} {start last : History}

theorem step (view : Image a xs) (small : i < 10) :
    Take a k v i (if i = k then v else item xs i) := by
  split
  · exact .replacement (by assumption)
  · exact .original (by assumption) (view.read small)

theorem loop (view : Image a xs) (small : i+n ≤ 10)
    (writes : Writes dst le i (input xs k v i n) ys start last) :
    Loop a dst le k v i n ys start last := by
  induction n generalizing i ys start with
  | zero =>
    rw [input] at writes
    cases writes
    exact .stop
  | succ n ih =>
    rw [input] at writes
    have before : i < 10 :=
      Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_succ n)) small
    rw [Nat.add_succ,← Nat.succ_add] at small
    cases writes with
    | cons scalar write read rest =>
      exact .next (step view before) (.cons scalar write read .nil) (ih small rest)

structure Copied (a : Snapshot) (n k : Nat) (v : Datum) (ys : Column) : Prop where
  independent : Independent a.record n
  byteResult : ∃ raw log,
    Stored a.record.view.element n a.little raw ys log ∧
    Loop a (fresh a.record.view.element n) a.little k v 0 n ys [] log

theorem copied (view : Image a xs) (small : n ≤ 10) (free : Independent a.record n)
    (decoded : normalize a.record.view.element (input xs k v 0 n) = some ys) :
    Copied a n k v ys := by
  obtain ⟨log,done⟩ := TypedSameType.completed small (input_length _ _ _ _ _) decoded a.little
  have fit : 0+n ≤ 10 := by rw [Nat.zero_add];exact small
  exact ⟨free,_,log,done,loop view fit done.writes⟩
end JsProof.Test262.TypedWith
