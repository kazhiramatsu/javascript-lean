import Test262ArrayHookCall

/-!
Discharge the end-method prelude without assuming that the receiver
keeps its initial array length after a user accessor has run.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayHook
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open KeyedTable.Read (take word text number Reader)
open IteratorCells (State Memory plain literal Elements)
open IteratorCells.Read (binding value array)
open IteratorCells.Id (root source control expected repeated arrayCtor arrayProto global)
open Assign (lengthKey indexKey)
open ArrayThis.Read (returned bool endLine)
open ArrayPrepare.Read (small raises endRaises)
open Iteration
open IteratorCopy.Read (endAssertion)
open IteratorBuild.Read (same)
open ArrayThis (checkedField checked_get methodId variableSlot)
open ArrayPrepare (functionProto callId rangeProto freshError exception)
open ArrayEdge (pushId push)
open IteratorMutate (setValue assigned)
open Assignments (ascii)

open ArrayCopy (boolProto)
open ArrayAt.Read (series)
open IteratorCells.Id (numberProto stringProto)

open ArrayBorrow (slot name)
open ArrayOrder.Read (post)
open Properties (Fields)
open IteratorMutate (increment increased)

variable {p : Program} {h t u : Memory} {v : V} {one : Bool}

theorem measured (p : Program)
    (size : checkedField h source lengthKey (num (startLength one)) = true) :
    ArrayEdit.measure p.ops h source = some (.normal (.natural (startLength one)),h) := by
  have hit : p.ops.base.get h source lengthKey =
      some (.normal (num (startLength one)),h) :=
    get_iff.mp (Indexed.get_data (of_decide_eq_true size) p.calls)
  rw [ArrayEdit.measure,hit]
  change some (Completion.normal (ArraySearch.truncate (.ofNat (startLength one))),h) = _
  rw [ArraySearch.trunc_nat (n:=startLength one) (by cases one <;> decide)]

theorem removing (m : p.method = .pop ∨ p.method = .shift)
    (size : checkedField h source lengthKey (num (startLength true)) = true)
    (got : p.ops.base.get h source (indexKey 0) = some (.normal v,t)) :
    ArrayEnds.prepare p.ops h p.method (.object source) p.values =
      some (.normal (ArrayEnds.remove source 0 0 v),t) := by
  rw [ArrayEnds.captured (i:=source) (t:=h) rfl (measured p size)]
  rcases m with eq|eq <;> rw [eq] <;> exact ArrayEnds.read_value got

theorem inserting (m : p.method = .push ∨ p.method = .unshift)
    (size : checkedField h source lengthKey (num (startLength false)) = true)
    (arg : [v] = p.values) :
    ArrayEnds.prepare p.ops h p.method (.object source) p.values =
      some (.normal (ArrayEnds.insert source 0 0 [v]),h) := by
  rw [ArrayEnds.captured (i:=source) (t:=h) rfl (measured p size),← arg]
  rcases m with eq|eq <;> rw [eq] <;> rfl

theorem erased (ok : p.ops.erase h source (indexKey 0) = some (.normal (),t)) :
    Deletion.Removed h source (indexKey 0) (.normal true,t) := by
  obtain ⟨⟨status,_⟩,deleted,eq⟩ := ArrayBorrow.deleted ok
  cases status with
  | normal b => cases b <;> cases eq;exact deleted
  | _ => cases eq
end JsProof.Test262.ArrayHook
