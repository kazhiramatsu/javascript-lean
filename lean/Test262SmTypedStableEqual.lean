import Test262SmTypedStableSort
import Test262TypedSortStableComparator
import Test262TypedSortStableCodec

/-!
Every number less than four has the same comparison bucket. A stable sort keeps the entire leading triple in input order, even though the actual numeric values descend. The argument covers every tail length and every permissible comparison schedule.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
set_option exponentiation.threshold 4096

namespace JsProof.Test262.SmTypedStable
open Objects
open Values (Number Datum)
open GeneratorMeta (flag key num V unpack repack guarded)
open JsProof.Test262.Runtime (Lexeme Tokens)
open AsyncFromSync (take)
open TypedArrayStates (target targetId)
open TypedArrays (Element Witness)
open TypedColumn (Built Writes Normalized)
open ByteConversions (Column atIndex)
open DataViews (Encoding Update Admits History)
open TypedArrayIndex (Snapshot Valid Classified)
open TypedArrayWrite (fromHeap fromView ElementWrite)
open SmTypedSet (config live bytesOf)
open SmTypedSeries

open TypedSortStable (cmp ordered normalized grade Below)
open TypedArrays.NatSort (insert sort Sorted)

def input (k : Nat) := 2 :: 1 :: 0 :: List.replicate k 4

theorem size (k : Nat) : (input k).length = k+3 := by
  rw [input,List.length_cons,List.length_cons,List.length_cons,List.length_replicate]

theorem small (k : Nat) : Below (input k) := by
  intro x member
  cases member with
  | head => decide
  | tail _ t =>
    cases t with
    | head => decide
    | tail _ t =>
      cases t with
      | head => decide
      | tail _ t =>
        have eq := (List.mem_replicate.mp t).2
        cases eq;decide

theorem constant (k : Nat) : sort grade (List.replicate k 4) = List.replicate k 4 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,sort,ih]
    cases k with
    | zero => rfl
    | succ k => rw [List.replicate_succ,TypedArrays.NatSort.insert,ite_eq_left (Int.le_refl _)]

theorem fixed (k : Nat) : sort grade (input k) = input k := by
  rw [input,sort,sort,sort,constant]
  have le : insert grade 0 (List.replicate k 4) = 0 :: List.replicate k 4 := by
    cases k
    · rfl
    · rw [List.replicate_succ,TypedArrays.NatSort.insert,ite_eq_left (by decide : grade 0 ≤ grade 4)]
  rw [le,TypedArrays.NatSort.insert,ite_eq_left (by decide : grade 1 ≤ grade 0),
    TypedArrays.NatSort.insert,ite_eq_left (by decide : grade 2 ≤ grade 1)]

theorem stable (k : Nat) : Sorted false grade (input k) (input k) cmp := by
  have ok := ordered (small k)
  rw [fixed] at ok
  exact ok

def Compared (a : Snapshot) (i v : Nat) :=
  TypedWith.fetches a i (cell v) ∧ Harness.same (cell v) (cell v) = true

structure Result (k : Nat) (le : Bool) (s t : History) : Prop where
  sorted : Sorts .int8 (k+3) le grade cmp (input k) (input k) s t
  checked : ∀ pick, Admits pick t →
    let a := Snapshot.mk (view .int8 (k+3)) le (DataViews.replay pick t)
    Compared a 0 2 ∧ Compared a 1 1 ∧ Compared a 2 0

theorem run {k} (bounded : k+3 ≤ 4096) (le : Bool) : ∃ s t, Result k le s t := by
  have norm := normalized (e:=.int8) rfl (small k)
  obtain ⟨s,t,exec⟩ := SmTypedSeries.sorted (size k) bounded norm (stable k) norm le
  refine ⟨s,t,exec,?_⟩
  intro pick yes
  have check : ∀ i v, i < 10 → atIndex ((input k).map cell) i = some (cell v) →
      Compared (Snapshot.mk (view .int8 (k+3)) le (DataViews.replay pick t)) i v :=
    fun i v lt pos => ⟨exec.returned.state.fetch yes pos (TypedSearch.key_proof lt).canonical,
      (Harness.same_iff ..).mpr rfl⟩
  exact ⟨check 0 2 (by decide) rfl,check 1 1 (by decide) rfl,check 2 0 (by decide) rfl⟩

end JsProof.Test262.SmTypedStable
