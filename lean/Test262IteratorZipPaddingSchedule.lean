import Test262IteratorZipPaddingRun

/-!
The proof enumerator is replaceable. A kernel witness covers every
pair allowed by both source bounds. An empty schedule, a missing
boundary or a truncated row cannot serve as that witness.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipPadding
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open IteratorZipProxy (Memory initial dense literal proxy custom expect Opened opened)

def row (n : Nat) : Nat → List Pair
  | 0 => [(n,0)]
  | k+1 => row n k ++ [(n,k+1)]

def grid (extra : Nat) : Nat → List Pair
  | 0 => row 0 extra
  | n+1 => grid extra n ++ row (n+1) (n+1+extra)

def schedule (p : Program) := grid p.extra p.last

theorem row_covers {k last} (n : Nat) (le : k ≤ last) : (n,k) ∈ row n last := by
  induction last with
  | zero =>
    have z := Nat.eq_zero_of_le_zero le
    cases z
    exact .head _
  | succ m ih =>
    rw [row]
    rcases Nat.eq_or_lt_of_le le with rfl|lt
    · exact List.mem_append_right _ (.head _)
    · exact List.mem_append_left _ (ih (Nat.le_of_lt_succ lt))

theorem grid_covers {n k last extra} (outer : n ≤ last) (inner : k ≤ n + extra) :
    (n,k) ∈ grid extra last := by
  induction last with
  | zero =>
    have z := Nat.eq_zero_of_le_zero outer
    cases z
    rw [Nat.zero_add] at inner
    exact row_covers _ inner
  | succ m ih =>
    rw [grid]
    rcases Nat.eq_or_lt_of_le outer with rfl|lt
    · exact List.mem_append_right _ (row_covers _ inner)
    · exact List.mem_append_left _ (ih (Nat.le_of_lt_succ lt))

def verify (p : Program) := before p.body && (schedule p).all (check p)

inductive Batch (p : Program) : List Pair → Prop where
  | empty : Batch p []
  | more (pair : Pair) (tail : List Pair) (yes : check p pair = true)
      (rest : Batch p tail) : Batch p (pair::tail)

theorem Batch.all {p pairs} (ok : Batch p pairs) : pairs.all (check p) = true := by
  induction ok with
  | empty => rfl
  | more _ _ yes _ ih => rw [List.all_cons,yes,ih];rfl

def Passed (p : Program) : Prop :=
  before p.body = true ∧ ∀ n k, n ≤ p.last → k ≤ n + p.extra → Matches p.body n k

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Values.checked_all] at ok
  exact ⟨ok.1,fun n k outer inner => checked (ok.2 (n,k) (grid_covers outer inner))⟩

theorem complete {p} (first : before p.body = true) (items : Batch p (schedule p)) :
    Passed p := by
  apply verified
  rw [verify,first,items.all]
  rfl

end JsProof.Test262.IteratorZipPadding
