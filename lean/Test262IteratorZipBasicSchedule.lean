import Test262IteratorZipBasicHarness

/-!
Width is the only parameter consulted by padding callbacks.
Reduce each width independently, then invoke the arbitrary-column
theorem to cover the entire helper schedule with its actual arrays.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IteratorZipBasic
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open GeneratorMeta (ascii hidden)
open IteratorZip (symbol cursorNext helperProto requestFn findId root routine)
open IteratorDraft (ctor arrayProto valuesId arrayIterProto)
open Iteration
open Assignment.Closing (Hooks returnKey)
open Keyed.Constructor (nextKey)
open Assign (lengthKey indexKey)

open Iteration.Zip (Mode atColumn)
open Iteration.Zip.Dense (Column Verdict)
abbrev Pair := Trial × Nat

def scheduleTrials : List Trial → List Pair
  | [] => []
  | t::ts => (t,0)::(t,1)::(t,2)::(t,3)::scheduleTrials ts

def schedule (p : Program) := scheduleTrials p.trials

theorem covers {t : Trial} {ts : List Trial} {n : Nat} (used : t ∈ ts) (small : n ≤ 3) :
    (t,n) ∈ scheduleTrials ts := by
  induction used with
  | head =>
    rw [scheduleTrials]
    cases n with
    | zero => exact .head _
    | succ n =>
      cases n with
      | zero => exact .tail _ (.head _)
      | succ n =>
        cases n with
        | zero => exact .tail _ (.tail _ (.head _))
        | succ n =>
          have eq := Nat.eq_zero_of_le_zero
            (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ small)))
          cases eq
          exact .tail _ (.tail _ (.tail _ (.head _)))
  | tail _ _ ih => exact .tail _ (.tail _ (.tail _ (.tail _ ih)))

def trialOk (p : Program) (pair : Pair) : Bool :=
  check p.keyed p.requested pair.1 pair.2

def verify (p : Program) := (schedule p).all (trialOk p)

inductive Batch (p : Program) : List Pair → Prop where
  | empty : Batch p []
  | more (pair : Pair) (tail : List Pair) (yes : trialOk p pair = true)
      (rest : Batch p tail) : Batch p (pair::tail)

theorem Batch.all {p pairs} (ok : Batch p pairs) : pairs.all (trialOk p) = true := by
  induction ok with
  | empty => rfl
  | more _ _ yes _ ih => rw [List.all_cons,yes,ih];rfl

def Passed (p : Program) : Prop :=
  combinations.length = 156 ∧ ∀ trial ∈ p.trials, ∀ xs ∈ combinations,
    ForInputs p.keyed p.requested trial xs

theorem every_width {p} (ok : verify p = true) {t} (used : t ∈ p.trials)
    {xs} (safe : Eligible xs) : ForInputs p.keyed p.requested t xs := by
  rw [verify,Values.checked_all] at ok
  exact observes safe (checked (ok _ (covers used safe.1)))

theorem verified {p} (ok : verify p = true) : Passed p :=
  ⟨count,fun _ used _ h => every_width ok used (helper_input h)⟩

theorem batch_verified {p} (items : Batch p (schedule p)) : Passed p := verified items.all
end JsProof.Test262.IteratorZipBasic
