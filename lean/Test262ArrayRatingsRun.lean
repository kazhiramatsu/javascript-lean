import Test262ArrayRatingsEffects
import Test262ArrayRatingsSource

/-!
Combine the dense sort and reduce machines. The comparator's pure
lookup, return value and order predicate are connected in ratings.
The induction on runs certifies the complete sequence of reduction
events, with no assumption on the implementation's choice of sort.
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

open ArrayCallback (Ops Request Progress Event Loop Invocation Visits Executes indexValue)
open ArrayCallback.Dense (base data)

def verify (bs : List Block) (c : Target) :=
  bs.all (Block.ok c.compact) &&
    decide (size bs ≤ Arrays.maxLength ∧ size bs = c.length ∧ result c.compact bs = c.word)

def Executed (rows : List Row) (c : Target) (call : Calls Unit) (h : Memory) :=
  let xs := sortedRows Row.grade rows
  let keyer := gradeOf Row.grade rows
  Get call (initial rows) 0 lengthKey (.object 0) 1 (.normal (num c.length),initial rows) ∧
  Get call (initial rows) 0 sortKey (.object 0) 2
    (.normal (.object (sortMethod rows)),initial rows) ∧
  ArraySort.Executes (ArraySort.Dense.ops call (comparator rows) keyer) (initial rows)
    (ArraySort.Dense.request 0 (comparator rows)) (.normal (.object 0),h) rows.length ∧
  Filled h 0 0 (xs.map address) ∧ Shape h 0 rows.length ∧
  Framed (initial rows) h 0 ∧ Members h rows ∧
  Get call h 0 foldKey (.object 0) 2 (.normal (.object (foldMethod rows)),h) ∧
  Executes (foldOps call (reducer rows) c.compact) h (foldRequest (reducer rows))
    ⟨.normal (value c.word),h,events (reducer rows) c.compact [] 0 xs⟩

def Passed (bs : List Block) (c : Target) :=
  let rows := expand bs
  (∀ r ∈ rows, 65 ≤ r.nameHead ∧ r.nameHead ≤ 90 ∧ ∀ u ∈ r.rest, 48 ≤ u ∧ u ≤ 57) ∧
  rows.length ≤ Arrays.maxLength ∧ rows.length = c.length ∧
  ∀ call, ∃ h, Executed rows c call h

theorem ran {bs : List Block} {c : Target} (ok : verify bs c = true) : Passed bs c := by
  rw [verify,Bool.and_eq_true] at ok
  obtain ⟨small,length,answer⟩ := of_decide_eq_true ok.2
  rw [← count_rows] at small length
  refine ⟨fun _ member => names ok.1 member,small,length,?_⟩
  intro call
  let rows := expand bs
  have receiverNode : (initial rows).node 0 =
      some (buffer (some (arrayProto rows)) (storage rows)) := rfl
  have fits : (storage rows).length ≤ Arrays.maxLength := by rw [size_storage];exact small
  obtain ⟨sorted,_,all⟩ := dense_sort bs
  have len := sorted.length
  change ((sortedRows Row.grade rows).map address).length = (storage rows).length at len
  rw [List.length_map,size_storage] at len
  obtain ⟨h,machine,shape,frame,filled⟩ :=
    ArraySort.Dense.execute call (comparator rows) receiverNode fits sorted
  rw [size_storage] at machine shape
  have items := retained frame
  have fold := performed call (reducer rows) c.compact shape items all len filled
  rw [folded ok.1,answer] at fold
  have first : Get call (initial rows) 0 lengthKey (.object 0) 1
      (.normal (num c.length),initial rows) := by
    have own : (receiver rows).own lengthKey = some (Arrays.lengthDesc c.length true) := by
      rw [← length]
      change some (Arrays.lengthDesc (storage rows).length true) = _
      rw [size_storage]
    exact ⟨_,.own receiverNode own,.data⟩
  exact ⟨h,first,sort_lookup call small,machine,filled,shape,frame,items,
    fold_lookup call small frame,fold⟩
end JsProof.Test262.ArrayRatings
