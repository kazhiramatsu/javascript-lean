import Test262TypedSpeciesDefaultCreate
import Test262TypedStaticStoreBytes
import Test262TypedSpan

/-!
ECMA-262 (2025) §23.2.4.3. Use the concrete intrinsic constructor
selected by the receiver's element kind. No species lookup. Given
fresh allocation, every in-bounds write is reflected in the byte
store for every admissible NaN encoding.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSameType
open Values Objects
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayIndex (Snapshot)
open ByteConversions (Column atIndex)
open DataViews (Bytes History Encoding Update Admits replay)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding same raises finish)
open TypedColumn (normalize Writes Normalized)
open TypedSpeciesDefault (returned fresh fresh_length valid_result)
open TypedArrays.Species (Created Arguments Sufficient)
open TypedArrayFamily (address)

def intrinsic (e : Element) := address .constructor e

def allocate (e : Element) (n : Nat) :=
  returned (intrinsic e) (.size n) (fresh e n) id

structure Allocated (e : Element) (n : Nat) : Prop where
  construct : ∀ h, Created (allocate e n) e (.size n) (intrinsic e) h (.normal (fresh e n),h)
  size : (fresh e n).length = some n
  same : (fresh e n).view.element = e
  fixed : (fresh e n).view.fixed = some n

theorem allocated (e : Element) (n : Nat) : Allocated e n := by
  have enough : Sufficient e (.size n) (fresh e n) :=
    ⟨⟨_,fresh_length _ _,Nat.le_refl _⟩,rfl⟩
  refine ⟨fun h => .normal (a:=.object (fresh e n).id) (t:=h) ?_ ?_,fresh_length _ _,rfl,rfl⟩
  · change (if intrinsic e = intrinsic e ∧ TypedArrays.Species.Arguments.size n = .size n then _ else _) = _
    rw [ite_eq_left ⟨rfl,rfl⟩];rfl
  · exact Prod.ext (TypedArrays.Species.validated.mpr ⟨valid_result (fresh_length _ _),enough⟩) rfl

abbrev Independent (src : Witness) (n : Nat) :=
  src.id ≠ (fresh src.view.element n).id ∧ src.view.buffer ≠ (fresh src.view.element n).view.buffer

def output (e : Element) (n : Nat) (le : Bool) (pick : Encoding) (log : History) : Snapshot :=
  ⟨fresh e n,le,replay pick log⟩

structure Stored (e : Element) (n : Nat) (le : Bool) (xs ys : Column) (log : History) : Prop where
  allocated : Allocated e n
  writes : Writes (fresh e n) le 0 xs ys [] log
  filled : xs.length = n
  size : ys.length = n
  existsEncoding : ∃ pick, Admits pick log
  reads : ∀ pick, Admits pick log →
    TypedSpan.Indexed (fresh e n) le (replay pick log) ys

variable {src : Witness} {e : Element} {n : Nat} {le : Bool} {xs ys : Column} {log : History}

theorem stored (small : n ≤ 10) (full : xs.length = n)
    (writes : Writes (fresh e n) le 0 xs ys [] log) : Stored e n le xs ys log := by
  have size := writes.normalized.length.trans full
  have measured : (fresh e n).length = some ys.length := by rw [size,fresh_length]
  have short := Nat.le_trans (Nat.le_of_eq size) small
  refine ⟨allocated e n,writes,full,size,⟨_,writes.admits⟩,fun pick allowed =>
    TypedSpan.indexed measured short ?_⟩
  intro i x hit
  have value := writes.read allowed hit
  rw [Nat.zero_add] at value
  exact value

theorem completed (small : n ≤ 10) (full : xs.length = n)
    (decoded : normalize e xs = some ys) (le : Bool) : ∃ log, Stored e n le xs ys log := by
  have ready : Normalized (fresh e n).view.element xs ys := TypedColumn.normalize_iff.mp decoded
  obtain ⟨log,writes⟩ := ready.written le 0 []
  exact ⟨log,stored small full writes⟩

theorem separate (free : Independent src n) (done : Stored src.view.element n le xs ys log)
    (pick : Encoding) (i : Nat) :
    replay pick log src.view.buffer i = replay pick [] src.view.buffer i :=
  TypedStaticStore.separate done.writes pick _ i free.2

end JsProof.Test262.TypedSameType
