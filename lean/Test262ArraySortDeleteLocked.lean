import Test262ArraySortDeleteOrdinary

/-!
Both admissible permutations first commit two indexed writes.
Deleting the next property fails in both cases. The final order
assertion distinguishes the two results.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArraySortDelete
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text Reader)
open IteratorCells (State Memory plain literal)
open IteratorCells.Id (source arrayProto root control mapFn global)
open ArrayThis.Read (eq3 returned)
open ArrayThis (checkedField checked_get methodId)
open Assign (lengthKey indexKey)
open Assignments (ascii)
open ArraySort.Abort (Allowed)
open TypedArrays.Order (Query)
open ArraySortPair (data)
open ArraySort (SortKey Keyer)
namespace Ordinary
set_option exponentiation.threshold 4096

def result (up : Bool) :=
  if up then
    (locked.put (indexKey 0) (.fresh (data 1))).put (indexKey 1) (.fresh (data 2))
  else locked

def asArray (xs : List Datum) := literal (xs.map some)
def accepts (up : Bool) (xs : List Datum) : Bool :=
  let (i,t) := (withArray (result up)).allocate (asArray xs)
  ArrayFlat.compare t (.object source) (.object i)

def Equal (up : Bool) (xs : List Datum) :=
  let (i,t) := (withArray (result up)).allocate (asArray xs)
  ArrayFlat.EqualElements t (.object source) (.object i)

theorem compared {up xs} (ok : accepts up xs = true) : Equal up xs := ArrayFlat.compared ok

structure Failed (up : Bool) : Prop where
  writes : ArrayRange.Steps operations.range (withArray locked)
    (ArraySort.puts source 0 (values up)) (.normal (),withArray (result up))
  fail : Deletion.Removed (withArray (result up)) source (indexKey 2)
    (.normal false,withArray (result up))
  abrupt : ArrayRange.Steps operations.range (withArray locked)
    (ArraySort.script plan (values up)) (.typeError,withArray (result up))
  remains : (result up).own (indexKey 2) = some (.data changed true false false)

theorem failed (up : Bool) : Failed up := by
  have done : ArrayRange.Steps operations.range (withArray locked)
      (ArraySort.puts source 0 (values up)) (.normal (),withArray (result up)) := by
    apply ArrayRange.perform_iff.mp
    cases up <;> kernel_rfl
  have no : Deletion.remove (withArray (result up)) source (indexKey 2) =
      some (.normal false,withArray (result up)) := by cases up <;> kernel_rfl
  have stop : ArrayRange.Steps operations.range (withArray (result up))
      (ArraySort.deletions source 2 1) (.typeError,withArray (result up)) := by
    refine ArrayRange.Steps.typeError ?_
    change (Deletion.remove _ source (indexKey 2)).map ArrayBorrow.requireOK = _
    rw [no];rfl
  refine ⟨done,Deletion.remove_iff.mp no,?_,?_⟩
  · cases up <;> exact done.append stop
  · cases up <;> rfl

theorem all_permutations {xs : List V} (legal : xs.Perm initial) :
    ∃ t, ArrayRange.Steps operations.range (withArray locked)
      (ArraySort.script plan xs) (.typeError,t) ∧
      Deletion.Removed t source (indexKey 2) (.normal false,t) := by
  obtain ⟨up,rfl⟩ := exhaustive legal
  exact ⟨_,(failed up).abrupt,(failed up).fail⟩

def expected : List Datum := [.number (.ofNat 1),.number (.ofNat 2),negative]

theorem order_matters (up : Bool) : accepts up expected = up := by cases up <;> kernel_rfl

end Ordinary
end JsProof.Test262.ArraySortDelete
