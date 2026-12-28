import Test262TypedRangeRealm
import Test262TypedSetTablesReady
import Test262IteratorResizeMemory

/-!
Consecutive integer cells in the common lossless subset of the
typed arrays. A small, reusable theorem avoids re-encoding the same
cells for every constructor, row and helper factory.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedRange
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArraySetup (factories)
open TypedArrayStates (Layout targetId target bufferId)
open ByteConversions (Column atIndex)
open DataViews (Bytes)
open TypedArrayIndex (Snapshot exactCell)
open TypedArrayResize (format)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts)
open TypedCallback.Read (binding raises simple same finish nat increment)
open TypedArrays.Ranges (Request Plan Ops Runs prepare live original)
open TypedSetGate (isBig)
open ArrayRange (Copy)

open TypedSetTables (Initialized Supply)
open ForOf.Resize (conversion scalar)

def literal (k : Family) (i : Nat) : Datum :=
  if isBig k then .big (.ofNat i) else .number (.ofNat i)

def bounded (k : Family) (x : Datum) : Nat → Bool
  | 0 => false
  | n+1 => decide (x = literal k n) || bounded k x n

def supported (k : Family) (xs : Column) :=
  decide (k ≠ .all) && Supply.factory.support .mutable xs && xs.all (fun x => bounded k x 11)

variable {k : Family} {e : Element} {f : Factory} {xs : Column} {d : Datum}
  {half : Bool} {flags : Features} {n : Nat}

theorem bounded_value (ok : bounded k d n = true) : ∃ j, j < n ∧ d = literal k j := by
  induction n with
  | zero => cases ok
  | succ j ih =>
    rw [bounded,Bool.or_eq_true] at ok
    rcases ok with a|a
    · exact ⟨_,Nat.lt_succ_self j,of_decide_eq_true a⟩
    obtain ⟨m,le,eq⟩ := ih a
    exact ⟨m,Nat.lt_succ_of_lt le,eq⟩

theorem digit (single : k ≠ .all) (seen : e ∈ k.elements half)
    (ok : bounded k d 11 = true) : exactCell e d = true := by
  obtain ⟨j,small,rfl⟩ := bounded_value ok
  have eq : (format e).big = isBig k := by
    rw [← TypedSetGate.content single seen];cases e <;> rfl
  have hit := ByteConversions.compare_iff.mpr (IteratorResize.small e small)
  have same : conversion e j = TypedArrayIndex.converted e (scalar e j) := by
    cases e <;> rfl
  rw [same] at hit
  rw [literal,← eq]
  exact hit

theorem stock (ok : supported k xs = true) (seen : e ∈ k.elements half)
    (visit : f ∈ factories .mutable flags) (le : Bool) :
    ∃ h, Initialized .factory xs e f le h := by
  obtain ⟨a,cells⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨family,ready⟩ := Bool.and_eq_true_iff.mp a
  refine TypedSetTables.initialized (flags:=flags) (policy:=.mutable) ready ?_ visit le
  exact (checked_all _ _).mpr fun _ hit =>
    digit (of_decide_eq_true family) seen ((checked_all _ _).mp cells _ hit)

def coordinates (xs : Column) (c : Copy) (n : Nat) : Nat → Column → Bool
  | _,[] => true
  | j,d::rest =>
    decide (atIndex xs (original c n j) = some d) && coordinates xs c n (j+1) rest

theorem coordinates_read {ys : Column} {c : Copy} {i j : Nat}
    (ok : coordinates xs c n i ys = true) (seen : atIndex ys j = some d) :
    atIndex xs (original c n (i+j)) = some d := by
  induction ys generalizing i j with
  | nil => cases seen
  | cons _ _ ih =>
    obtain ⟨first,tail⟩ := Bool.and_eq_true_iff.mp ok
    cases j with
    | zero => cases seen; exact of_decide_eq_true first
    | succ j =>
      have found := ih tail seen
      rw [Nat.add_assoc,Nat.add_comm 1] at found
      exact found
end JsProof.Test262.TypedRange
