import ObjectTypedSearchRun
import Test262TypedArrayIndexSearch
import Test262TypedCtorNewObserve

/-!
Proof of canonical property-key routing for the compact replay path.
The generic search laws allow arbitrary sizes. For the small dense
adapter use one-time proofs for indices 0 to 9. A window with no
visits needs no such assumption, even for a very large initial length.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedSearch
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element Witness)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (Layout target targetId bufferId)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open KeyedTable.Read (take word text datum Reader)
open Assignments (ascii)
open TypedCallback (Parts FamilyZero)
open TypedCallback.Read (binding raises simple same finish array nat)
open TypedCtorProto.Read (ending)

open ArraySearch (Method Window Offset)
open TypedArrays.Search (Backing Input SnapshotOf observe run Invoked)
open TypedArrayIndex (Valid Classified route has fetch)
open TypedCtorNew (Made Source)

set_option exponentiation.threshold 4096
set_option maxHeartbeats 1600000

def checkedKey (i : Nat) :=
  let n := Number.ofNat i
  decide (route (Assign.indexKey i) = some (.numeric n) ∧
    ByteConversions.integer (.number n) = some (.ofNat i) ∧ n ≠ .negZero)

theorem key0 : checkedKey 0 = true := by decide +kernel
theorem key1 : checkedKey 1 = true := by decide +kernel
theorem key2 : checkedKey 2 = true := by decide +kernel
theorem key3 : checkedKey 3 = true := by decide +kernel
theorem key4 : checkedKey 4 = true := by decide +kernel
theorem key5 : checkedKey 5 = true := by decide +kernel
theorem key6 : checkedKey 6 = true := by decide +kernel
theorem key7 : checkedKey 7 = true := by decide +kernel

theorem key8 : checkedKey 8 = true := by decide +kernel
theorem key9 : checkedKey 9 = true := by decide +kernel

theorem checked (i : Nat) (bound : i < 10) : checkedKey i = true := by
  cases i
  · exact key0
  rename_i i
  cases i
  · exact key1
  rename_i i
  cases i
  · exact key2
  rename_i i
  cases i
  · exact key3
  rename_i i
  cases i
  · exact key4
  rename_i i
  cases i
  · exact key5
  rename_i i
  cases i
  · exact key6
  rename_i i
  cases i
  · exact key7
  rename_i i
  cases i
  · exact key8
  rename_i i
  cases i
  · exact key9
  rename_i i
  exact False.elim (Nat.not_lt_of_ge (Nat.le_add_left _ _) bound)

structure KeyProof (i : Nat) : Prop where
  canonical : Classified (Assign.indexKey i) (.numeric (.ofNat i))
  valid : ∀ w : Witness, ∀ n, w.length = some n → i < n → Valid w (.ofNat i) i

theorem key_proof {i : Nat} (small : i < 10) : KeyProof i := by
  have yes := checked i small
  rw [checkedKey] at yes
  obtain ⟨tag,integer,sign⟩ := of_decide_eq_true yes
  exact ⟨TypedArrayIndex.classified_iff.mp tag,
    fun _ _ size bound => ⟨ByteConversions.integer_iff.mp integer,sign,_,size,bound⟩⟩
end JsProof.Test262.TypedSearch
