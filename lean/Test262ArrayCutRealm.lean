import Test262ArrayCutRead
import ObjectArraySpeciesTrace

/-!
The input is a plain object. The result, when allocation succeeds, is
an array. Use distinct write paths for the two receivers.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.ArrayCut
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

open ArrayEdge.Read (throwing)
open IteratorMutate (increment increased)

def sliceId := methodId
def spliceId := ArrayCopy.numberId
def getterId := control
def setterId := repeated

def prototype : Object :=
  let a := IteratorCells.arrayPrototype.put (key "slice")
    (.data (.object sliceId) true false true)
  a.put (key "splice") (.data (.object spliceId) true false true)

def base := ((ArrayBorrow.blank.setNode arrayProto prototype)
  |>.setNode getterId ArrayAt.fn).setNode setterId ArrayAt.fn

def initial (o g : Object) := (base.setNode source o).setNode global g

def species : ArraySpecies.Ops State :=
  {IteratorCells.species with
    isArray := fun h i => if i = source then some (.normal false,h) else none
    fresh := ArrayCopy.fresh}

def put (call : Calls State) (h : Memory) (i : ObjectId) (k : Key) (v : V) :=
  if i = source then
    (Objects.set call h i k v (.object i) h.nodes.length).map ArrayBorrow.requireOK
  else
    IteratorMutate.put h i k v

def ops (call : Calls State) : ArrayEdit.Ops State where
  base := ArraySearch.ordinary call ArrayBorrow.box (ArrayCopy.convert .plain)
  allocate := ArraySpecies.create species
  create := ArrayFrom.arrayDefine
  put := put call
  erase := ArrayBorrow.erase

variable {h t : Memory} {out : Outcome State Unit} {k : Key} {call : Calls State}
  {v : V} {n : Nat}

theorem writes (ok : put call h source k v = some out) :
    ∃ raw, Set call h source k v (.object source) h.nodes.length raw ∧
      ArrayBorrow.requireOK raw = out := by
  rw [put,ite_eq_left (Eq.refl source)] at ok
  obtain ⟨r,step,result⟩ := Assign.map_some ok
  exact ⟨r,set_iff.mpr step,result⟩

theorem allocation (call : Calls State) (h : Memory) (n : Nat) :
    (ops call).allocate h source n = ArrayCopy.fresh h n :=
  ArraySpecies.non_array (ops := species) (h:=h) (t:=h) (id:=source) rfl n

theorem capacity (call : Calls State) (h : Memory) (tooLarge : Arrays.maxLength < n) :
    (ops call).allocate h source n =
      some (.throwValue (exception rangeProto h).1,(exception rangeProto h).2) ∧
    ArraySpecies.Creates species h source n
      (.throwValue (exception rangeProto h).1,(exception rangeProto h).2) := by
  have raise : (ops call).allocate h source n =
      some (.throwValue (exception rangeProto h).1,(exception rangeProto h).2) := by
    rw [allocation,ArrayCopy.fresh,ite_eq_right (Nat.not_le_of_lt tooLarge)]
  exact ⟨raise,ArraySpecies.create_iff.mp raise⟩

theorem small_result (call : Calls State) (h : Memory) (fits : n ≤ Arrays.maxLength) :
    ∃ t, (ops call).allocate h source n = some (.normal h.nodes.length,t) ∧
      h.node h.nodes.length = none ∧
      t.node h.nodes.length = some (Arrays.build (some arrayProto) n []) := by
  rw [allocation]
  exact ArrayCopy.fresh_array h fits

theorem natural (call : Calls State) (h : Memory) (small : n ≤ ArraySearch.limit) :
    (ops call).base.convert h (num n) = some (.normal (.natural n),h) := by
  change some (Completion.normal (ArraySearch.truncate (.ofNat n)),h) = _
  rw [ArraySearch.trunc_nat (Nat.le_trans small (by decide))]

theorem measure (call : Calls State)
    (own : checkedField h source lengthKey (num n) = true) (small : n ≤ ArraySearch.limit) :
    ArrayEdit.measure (ops call) h source = some (.normal (.natural n),h) :=
  (ArrayEdit.measured (read:=get_iff.mp (Indexed.get_data (of_decide_eq_true own) call))).trans
    (natural call h small)
end JsProof.Test262.ArrayCut
