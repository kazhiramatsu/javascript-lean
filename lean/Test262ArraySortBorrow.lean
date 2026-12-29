import Test262TypedSortResizeCells
import Test262IteratorResizeEditInvoke
import ObjectArraySort

/-!
ECMA-262 (2025) §23.1.3.30 applied to an integer-indexed exotic receiver
with no own length override. In contrast to %TypedArray%.prototype.sort,
LengthOfArrayLike sees zero for out-of-bounds views. Sorting with skip-holes
does HasProperty followed by Get for each present index, before the first
comparison. The key parameter supplies only the value-order projection.
Effects of external comparisons must be discharged separately.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortBorrow
open Values Objects
open GeneratorMeta (V num)
open TypedArrays (Element)
open TypedArrayResize (format)
open IteratorResize (Buffer Region Image owner)
open IteratorResizeCallback (cells)
open IteratorResizeEdit (memory base)
open TypedSortResize (column Reads read)
open TypedArrays.NatSort (scalar)
open ArraySort (Keyer)
open Resizable (Block)

def comparator (callback : Bool) : V :=
  if callback then .object TypedArrayStates.callbackId else .undef

def ops (r : Region) (big callback : Bool) (k : Keyer) : ArraySort.Ops Buffer where
  range := IteratorResizeEdit.ops r big
  comparison _ v := if v = comparator callback then some (some k) else none

def request (callback : Bool) : ArraySort.Request :=
  ⟨.sort,.object owner,comparator callback⟩

def plan (n : Nat) (k : Keyer) : ArraySort.Plan :=
  ⟨.sort,owner,owner,n,k⟩

variable {r : Region} {e : Element} {b : Block} {s : Buffer} {le : Bool} {i n : Nat}

theorem prepare (small : s.size ≤ 8) (r : Region) (big callback : Bool) (k : Keyer) :
    ArraySort.prepare (ops r big callback k) (memory s) (request callback) =
      some (.normal (plan (cells r s) k),memory s) := by
  have matchKey : (ops r big callback k).comparison (memory s) (request callback).comparator =
      some (some k) := by
    change (if comparator callback = comparator callback then some (some k) else none) = _
    rw [ite_eq_left (Eq.refl _)]
  rw [ArraySort.captured matchKey rfl (IteratorResizeEdit.measured r s big),
    ArraySearch.length_nat (Nat.le_trans (IteratorResizeEdit.size r s)
      (Nat.le_trans small (by decide)))]
  rfl

theorem advance (image : Image e le s b) (inside : i < cells r s)
    (callback : Bool) (k : Keyer) (acc : List V) :
    ArraySort.advance (ops r (format e).big callback k) (plan (cells r s) k)
      (memory s) i acc =
      some (.normal (acc ++ [scalar (format e).big (s.cell (r.offset+i))]),memory s) := by
  have hit := TypedRABBatch.read image inside
  have tag := TypedRABBatch.key_small image inside
  have present := IteratorResizeEdit.has (r:=r) (h:=memory s) image tag
  rw [hit.1] at present
  exact ArraySort.reads_present rfl present hit.2

theorem visits (image : Image e le s b) (range : i+n = cells r s)
    (callback : Bool) (k : Keyer) (acc : List V) :
    ArraySort.Visits (ops r (format e).big callback k) (plan (cells r s) k) (memory s) i acc
      (.normal (acc ++ (column r s i n).map (scalar (format e).big)),memory s) n := by
  induction n generalizing i acc with
  | zero =>
    rw [column,List.map_nil,List.append_nil]
    exact .done (Nat.not_lt.mpr (Nat.le_of_eq range.symm))
  | succ n ih =>
    have rest : i+1+n = cells r s := by rw [Nat.add_right_comm];exact range
    have inside : i < cells r s := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_of_eq rest)
    rw [column,List.map_cons]
    refine .more inside (advance image inside callback k acc) ?_
    have tail := ih rest (acc ++ [scalar (format e).big (s.cell (r.offset+i))])
    rw [List.append_assoc,List.singleton_append] at tail
    exact tail

structure Captured (r : Region) (e : Element) (le : Bool) (s : Buffer) (b : Block)
    (callback : Bool) (k : Keyer) (xs : List Nat) : Prop where
  image : Image e le s b
  length : (r.record e b).length.getD 0 = xs.length
  prepared : ArraySort.prepare (ops r (format e).big callback k) (memory s) (request callback) =
    some (.normal (plan xs.length k),memory s)
  indexed : Reads r s e le b 0 xs
  scanned : ArraySort.Visits (ops r (format e).big callback k) (plan xs.length k) (memory s)
    0 [] (.normal (xs.map (scalar (format e).big)),memory s) xs.length

def list (r : Region) (s : Buffer) := column r s 0 (cells r s)

theorem captured (image : Image e le s b) (r : Region) (callback : Bool) (k : Keyer) :
    Captured r e le s b callback k (list r s) := by
  have eq : (list r s).length = cells r s := TypedSortResize.column_length ..
  have count : 0+cells r s = cells r s := Nat.zero_add _
  refine ⟨image,?_,?_,read image (Nat.le_of_eq count),?_⟩
  · rw [IteratorResizeCallback.length_read image,eq]
  · rw [eq];exact prepare image.bound ..
  · rw [eq];exact visits image count callback k []

theorem outside (image : Image e le s b) (bad : r.length s.size = none) :
    list r s = [] ∧ (r.record e b).length.getD 0 = 0 := by
  rw [list,cells,IteratorResize.measured image,bad]
  exact ⟨rfl,rfl⟩

end JsProof.Test262.ArraySortBorrow
