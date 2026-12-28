import Test262TypedCallbackCountRead

/-!
One verified zero conversion per element type suffices for any
admitted vector length. Byte storage remains explicit even though the
kernel checks only the single-cell certificate and the length bound.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.TypedCallbackCount
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open TypedArrays (Element)
open TypedArrayFamily (Family Factory Features Visits)
open TypedArrayStates (targetId callbackId firstId secondId target)
open TypedArrayIndex (Sample Prepared Snapshot)
open ByteConversions (Column atIndex)
open ArrayCallback (Method Invocation Trail)
open KeyedTable.Read (take word text datum Reader Atom)
open Assignments (ascii)
open TypedCallback (Call Check Query)
open TypedCallback.Read (family named finish raises simple same method ret close binding increment)
open TypedArrayFamily (address shared parentNode holderNode)
open Assign (lengthKey)
open TypedCallbackLength (Installation Shadow)
open TypedCallback (FamilyZero sinkId)
open TypedArrays.Callback (Traversal)
open TypedArrays.Callback.Count (Job)


variable {fam : Family} {n i : Nat} {k : Element}

theorem length (fam : Family) (n : Nat) : (zeros fam n).length = n :=
  List.length_replicate

theorem exact {d : Datum} (hit : TypedArrayIndex.exactCell k d = true) (n : Nat) :
    (List.replicate n d).all (TypedArrayIndex.exactCell k) = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.all_cons,hit,ih]
    rfl

theorem offset (inside : i < n) : atIndex (zeros fam n) i = some (FamilyZero fam) := by
  unfold zeros
  induction n generalizing i with
  | zero => cases inside
  | succ n ih =>
    rw [List.replicate_succ]
    cases i
    · rfl
    · exact ih (Nat.lt_of_succ_lt_succ inside)

theorem expanded (one : (source fam 1).check = true) (small : n ≤ 4096) :
    (source fam n).check = true ∧ (TypedCallback.column fam (zeros fam n)).check = true := by
  have checked : (fam.elements true).all
      (fun e => decide ((zeros fam n).length ≤ 4096) && true &&
        (zeros fam n).all (TypedArrayIndex.exactCell e)) = true := by
    apply (Values.checked_all _ _).mpr
    intro e member
    have entry := (Values.checked_all _ _).mp (Bool.and_eq_true_iff.mp one).2 e member
    have init : TypedArrayIndex.exactCell e (FamilyZero fam) && true = true :=
      (Bool.and_eq_true_iff.mp entry).2
    have copies := exact (Bool.and_eq_true_iff.mp init).1 n
    rw [length,decide_eq_true small]
    exact Bool.and_eq_true_iff.mpr ⟨rfl,copies⟩
  exact ⟨Bool.and_eq_true_iff.mpr ⟨rfl,checked⟩,Bool.and_eq_true_iff.mpr ⟨rfl,checked⟩⟩

theorem physical {mem : DataViews.Bytes} {f : Factory} {little : Bool}
    (ready : Prepared (source fam n) k f little mem) (inside : i < n) :
    ((source fam n).snapshot k f little mem).value i = .primitive (FamilyZero fam) :=
  ready.liveValue rfl _ (offset inside)

theorem seen {fam : Family} {t : Trial} {event : ArrayCallback.Event}
    (hit : event ∈ (t.job fam).events 0 t.size) :
    event.index < t.size ∧ event = (t.job fam).event event.index := by
  obtain ⟨j,_,bound,rfl⟩ := TypedArrays.Callback.Count.position hit
  rw [Nat.zero_add] at bound
  exact ⟨bound,rfl⟩
end JsProof.Test262.TypedCallbackCount
