import Test262ArrayRatingsGrouping
import ObjectArraySortDenseRun
import ObjectArrayDenseLookup

/-!
The dense receiver owns all indices. Each distinct element object
has its own immutable name and rating throughout sort and reduce.
Separate prototype method slots witness both inherited calls.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayRatings
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open ArraySort.Ratings (Grade group buckets ranked stable_payload sortedRows entry stamp lookup
  address gradeOf identity_preserved unique_permutation)

open ArrayCallback.Dense (buffer)
open ArraySort.Dense (Shape Framed Filled)
open Assign (lengthKey indexKey)

abbrev Memory := Heap Unit

def nameKey := key "name"
def rating := key "rating"
def sortKey := key "sort"
def foldKey := key "reduce"
def arrayProto (rows : List Row) := rows.length+1
def root (rows : List Row) := rows.length+2
def comparator (rows : List Row) := rows.length+3
def reducer (rows : List Row) := rows.length+4
def sortMethod (rows : List Row) := rows.length+5
def foldMethod (rows : List Row) := rows.length+6

def value (s : Text) : V := .primitive (.text s)
def rowObject (proto : Nat) (r : Row) : Object :=
  {prototype:=some proto,properties:=[(nameKey,.fresh (value r.name)),
    (rating,.fresh (num r.grade.rating))]}

def parent (rows : List Row) : Object :=
  {prototype:=some (root rows),properties:=[
    (sortKey,.data (.object (sortMethod rows)) true false true),
    (foldKey,.data (.object (foldMethod rows)) true false true)]}

def storage (rows : List Row) := (stamp 0 rows).map address
def receiver (rows : List Row) := buffer (some (arrayProto rows)) (storage rows)

def initial (rows : List Row) : Memory :=
  ⟨receiver rows :: (rows.map (rowObject (root rows)) ++ [parent rows,{},{},{},{},{}]),()⟩

theorem count_stamp (rows : List Row) (i : Nat) : (stamp i rows).length = rows.length := by
  induction rows generalizing i with
  | nil => rfl
  | cons x xs ih => rw [stamp,List.length_cons,List.length_cons,ih]

theorem size_storage (rows : List Row) : (storage rows).length = rows.length := by
  rw [storage,List.length_map,count_stamp]

theorem prototype (rows : List Row) : (initial rows).node (arrayProto rows) = some (parent rows) := by
  suffices ∀ xs : List Row, (Heap.node
      (⟨xs.map (rowObject (root rows)) ++ [parent rows,{},{},{},{},{}],()⟩ : Memory))
      xs.length = some (parent rows) from this rows
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih => exact ih

def Members (h : Memory) (rows : List Row) :=
  ∀ i r, ArraySort.Ratings.lookup rows i = some r →
    h.node (i+1) = some (rowObject (root rows) r)

theorem present (rows : List Row) : Members (initial rows) rows := by
  suffices ∀ (xs : List Row) i r, ArraySort.Ratings.lookup xs i = some r →
      (Heap.node (⟨xs.map (rowObject (root rows)) ++ [parent rows,{},{},{},{},{}],()⟩ : Memory))
        i = some (rowObject (root rows) r) from this rows
  intro xs
  induction xs with
  | nil => intro i r h;cases h
  | cons x xs ih =>
    intro i r lookup
    cases i with
    | zero => cases lookup;rfl
    | succ i => exact ih i r lookup

theorem retained {rows : List Row} {t : Memory} (frame : Framed (initial rows) t 0) :
    Members t rows := by
  intro i r found
  rw [frame.1 _ (Nat.succ_ne_zero i)]
  exact present rows i r found

theorem sort_lookup (call : Calls Unit) {rows : List Row} (small : rows.length ≤ Arrays.maxLength) :
    Get call (initial rows) 0 sortKey (.object 0) 2
      (.normal (.object (sortMethod rows)),initial rows) := by
  have fits : (storage rows).length ≤ Arrays.maxLength := by rw [size_storage];exact small
  exact ArrayCallback.Dense.inherited (k:=sortKey) (w:=true) (e:=false) (c:=true)
    call rfl (by decide) fits rfl (prototype rows) rfl

theorem fold_lookup (call : Calls Unit) {rows : List Row} {t : Memory}
    (small : rows.length ≤ Arrays.maxLength) (frame : Framed (initial rows) t 0) :
    Get call t 0 foldKey (.object 0) 2 (.normal (.object (foldMethod rows)),t) := by
  obtain ⟨q,node,proto,fields⟩ := frame.2 (receiver rows) rfl
  have fits : (storage rows).length ≤ Arrays.maxLength := by rw [size_storage];exact small
  have none : q.own foldKey = none :=
    (fields foldKey rfl).trans (ArrayCallback.Dense.absent rfl (by decide) fits)
  have inherited : t.node (arrayProto rows) = some (parent rows) :=
    (frame.1 _ (Nat.succ_ne_zero rows.length)).trans (prototype rows)
  have own : (parent rows).own foldKey = some (.data (.object (foldMethod rows)) true false true) := rfl
  exact ⟨_,.parent node none proto (.own inherited own),.data⟩
end JsProof.Test262.ArrayRatings
