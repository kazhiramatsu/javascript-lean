import Test262TypedStaticStore

/-!
Each validated sequence overwrites a prefix of the selected view.
The suffix of a longer destination retains its old bytes. Distinct
backing stores are untouched. No particular NaN payload is required.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedStaticStore
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedCtorProto.Read (ending)
open TypedCtorBuffer.Read (thrower)
open TypedArrays.Static (Context Input Frame Phase End Ops Runs run)
open TypedArrays.Species (number)
open Assignment.Closing (Hooks)
open Keyed.Constructor (nextKey doneKey valueKey)
open Assign (lengthKey)


open TypedStaticGate (Method)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (History Admits Encoding Update)
open TypedArraySetup (Request)

open Iteration.Indexed (Cursor)
open TypedStaticGate (iteratorKey ordinary errorObject intrinsic concrete)
open TypedColumn (normalize image)
open TypedArrays.Static (Compatible)

open TypedArrayIndex (Snapshot region successive)
open TypedArraySetup (factories)
open DataViews (replay recorded)
open TypedStaticValues (State Memory Batch Source)


open TypedColumn (Writes update Normalized)
variable {w : Witness} {le : Bool} {i : Nat} {xs ys : Column} {start stop : History}

theorem bytesAfter (done : Writes w le i xs ys start stop) (pick : Encoding)
    (j : Nat) (high : (region w le (i+xs.length)).start ≤ j) :
    replay pick stop w.view.buffer j = replay pick start w.view.buffer j := by
  induction done with
  | nil => rfl
  | @cons x d n flag y i xs ys prior last _ _ _ _ ih =>
    have same : i+(x::xs).length = i+1+xs.length := by
      rw [List.length_cons,Nat.add_succ,Nat.succ_add]
    rw [same] at high
    have after : (region w le i).start + (region w le i).width ≤ j := by
      rw [successive]
      refine Nat.le_trans ?_ high
      change w.view.offset + _ ≤ w.view.offset + _
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _
    exact (ih high).trans ((recorded pick prior (update w le i n flag)).outside
      _ _ (.inr (.inr after)))

theorem unchanged (done : Writes w le i xs ys start stop) (pick : Encoding)
    (j : Nat) (high : i+xs.length ≤ j) :
    (Snapshot.mk w le (replay pick stop)).value j =
      (Snapshot.mk w le (replay pick start)).value j := by
  unfold Snapshot.value
  apply congrArg
  apply DataViews.pack_congr
  intro m _
  apply bytesAfter done
  exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ high) _) (Nat.le_add_right _ _)

theorem separate (done : Writes w le i xs ys start stop) (pick : Encoding)
    (id j : Nat) (other : id ≠ w.view.buffer) :
    replay pick stop id j = replay pick start id j := by
  induction done with
  | nil => rfl
  | @cons x d n flag y i xs ys prior last _ _ _ _ ih =>
    exact ih.trans ((recorded pick prior (update w le i n flag)).outside _ _ (.inl other))

def Valid (log : History) := ∀ u ∈ log, u.Valid

structure Committed (w : Witness) (le : Bool) (n : Nat) (xs ys : Column)
    (start stop : History) : Prop where
  small : n ≤ 10
  size : w.length = some n
  fits : xs.length ≤ n
  writes : Writes w le 0 xs ys start stop
  valid : Valid stop

variable {n : Nat}

theorem commit (small : n ≤ 10) (size : w.length = some n) (room : xs.length ≤ n)
    (decoded : normalize w.view.element xs = some ys) (little : Bool)
    (before : Valid start) : ∃ last, Committed w little n xs ys start last := by
  have ready := TypedColumn.normalize_iff.mp decoded
  obtain ⟨last,writes⟩ := ready.written (w:=w) little 0 start
  exact ⟨last,small,size,room,writes,writes.valid before⟩

theorem Committed.read (done : Committed w le n xs ys start stop) {pick : Encoding}
    (allowed : Admits pick stop) {i : Nat} {v : Datum} (present : atIndex ys i = some v)
    {S : Type} (call : Calls S) (heap : Heap S) (fuel : Nat) :
    TypedArrayIndex.fetch call ⟨w,le,replay pick stop⟩ heap (Assign.indexKey i)
      (.object w.id) fuel = some (.normal (.primitive v),heap) := by
  have inside := TypedArrayIndex.in_range.mp ⟨_,present⟩
  have ok := Nat.lt_of_lt_of_le inside
    (Nat.le_trans (Nat.le_of_eq done.writes.normalized.length) done.fits)
  have key := TypedSearch.key_proof (Nat.lt_of_lt_of_le ok done.small)
  have index := key.valid _ _ done.size ok
  let a := Snapshot.mk w le (replay pick stop)
  have result := (TypedArrayIndex.present (a:=a) key.canonical index heap fuel).2.2
  have read := done.writes.read allowed present
  rw [Nat.zero_add] at read
  rw [result,read]

theorem Committed.unchanged (done : Committed w le n xs ys start stop) (pick : Encoding)
    (j : Nat) (after : xs.length ≤ j) :
    (Snapshot.mk w le (replay pick stop)).value j =
      (Snapshot.mk w le (replay pick start)).value j :=
  TypedStaticStore.unchanged done.writes pick j (by rw [Nat.zero_add];exact after)

theorem Committed.admits (done : Committed w le n xs ys start stop) :
    Admits Update.word stop := DataViews.canonical done.valid
end JsProof.Test262.TypedStaticStore
