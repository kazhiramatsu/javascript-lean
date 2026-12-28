import Test262ArrayConcatSparseRead

/-!
Allocate a new empty receiver for each call. Its species is resolved
before either segment. The object has no indexed values anywhere in
its prototype chain, a fact checked against the post-allocation heap.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayConcatSparse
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
open IteratorCells.Id (objectCtor)
open Assignments (ascii)
open ArrayEdge.Read (throwing)
open IteratorMutate (setValue assigned)
open ArrayConcatItems (spread spreadKey symbolCtor methodKey Reads defineId)
open ArrayConcat.Sparse (free)


def brand (id : Nat) : ArrayConcatItems.Brand := fun h i =>
  if i = id ∨ i = arrayProto then some (.normal true,h)
  else if i = control then some (.normal false,h) else none

def ops (id : Nat) := ArrayConcatItems.build (brand id) ArrayCopy.inactive

def ready (h : Memory) (id n : Nat) :=
  checkedField h id spreadKey .undef && checkedField h id lengthKey (num 0) &&
    checkedField h control spreadKey (flag true) && checkedField h control lengthKey (num n) &&
    free h control n

variable {id n i : Nat} {h : Memory}

theorem ordinary (id : Nat) : ArraySearch.Gap.Plain (ops id).range.edit.base :=
  ⟨ArrayCopy.inactive,ArrayBorrow.box,ArrayCopy.convert .plain,rfl⟩

theorem measured (size : checkedField h i lengthKey (num n) = true) :
    ArrayEdit.measure (ops id).range.edit h i =
      some (.normal (ArraySearch.truncate (.ofNat n)),h) := by
  have read : (ops id).range.edit.base.get h i lengthKey = some (.normal (num n),h) :=
    get_iff.mp (Indexed.get_data (of_decide_eq_true size) ArrayCopy.inactive)
  rw [ArrayEdit.measured read]
  rfl

set_option exponentiation.threshold 4096

theorem segments (ok : ready h id n = true) :
    ArrayConcat.segment (ops id) h (.object id) = some (.normal (.spread id 0),h) ∧
    ArrayConcat.segment (ops id) h (.object control) = some (.normal (.spread control n),h) ∧
    free h control n = true := by
  obtain ⟨ok,empty⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,size⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ok,symbol⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨absent,zero⟩ := Bool.and_eq_true_iff.mp ok
  have read : (ops id).range.edit.base.get h id (.symbol (ops id).spreadSymbol) =
      some (.normal .undef,h) :=
    get_iff.mp (Indexed.get_data (of_decide_eq_true absent) ArrayCopy.inactive)
  have array : (ops id).isArray h id = some (.normal true,h) :=
    ite_eq_left (Or.inl rfl : id = id ∨ id = arrayProto)
  have flagRead : (ops id).range.edit.base.get h control (.symbol (ops id).spreadSymbol) =
      some (.normal (flag true),h) :=
    get_iff.mp (Indexed.get_data (of_decide_eq_true symbol) ArrayCopy.inactive)
  have yes : ArrayConcat.spreadable (ops id) h control = some (.normal true,h) :=
    ArrayConcat.explicit_flag (ops:=ops id) (x:=flag true) flagRead (by intro eq;cases eq)
  have arg := ArrayConcat.measured yes (measured size)
  rw [ArraySearch.length_nat (ArrayConcat.Sparse.limit empty)] at arg
  exact ⟨ArrayConcat.Order.empty (ops:=ops id) read array (measured zero),arg,empty⟩
end JsProof.Test262.ArrayConcatSparse
