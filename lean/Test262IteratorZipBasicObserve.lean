import Test262IteratorZipBasicSequence

/-!
The unpadded helper, each additional longest-mode iteration and
the final next() have separate obligations. In strict mode the
expected exception is controlled by the input lengths, independently
of the request machine's active slots and completion bits.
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
open Iteration.Zip.Dense (minimum maximum lanes request rounds)

def minInput : Inputs → Nat
  | [] => 0
  | [xs] => xs.length
  | xs::ys::rest => Nat.min xs.length (minInput (ys::rest))

def maxInput : Inputs → Nat
  | [] => 0
  | xs::rest => Nat.max xs.length (maxInput rest)

theorem limits (trial : Trial) (j : Nat) (xs : Inputs) :
    minimum (columns trial j xs) = minInput xs ∧
    maximum (columns trial j xs) = maxInput xs := by
  induction xs generalizing j with
  | nil => exact ⟨rfl,rfl⟩
  | cons v xs ih =>
    have eq := ih (j+1)
    refine ⟨?_,congrArg (Nat.max v.length) eq.2⟩
    cases xs with
    | nil => rfl
    | cons => exact congrArg (Nat.min v.length) eq.1

def answerRows (mode : Mode) (xs : Inputs) :=
  if mode = .longest then maxInput xs else minInput xs

def finalAnswer (mode : Mode) (xs : Inputs) : Verdict :=
  if mode = .strict ∧ minInput xs ≠ maxInput xs then .mismatch else .done

def RowChecked (keyed : Bool) (mode : Mode) (trial : Trial) (xs : Inputs) (i : Nat) : Prop :=
  let cs := columns trial 0 xs
  let actual := cs.map (Zip.Dense.read i)
  (request mode cs i).1.verdict = .row actual ∧
    (request mode cs i).2 = .ready (i+1) ∧
    (∀ record, Zip.Columns mode (lanes record mode i cs) (lanes record mode (i+1) cs) actual) ∧
    (i < minInput xs → actual = direct i xs) ∧
    (minInput xs ≤ i → mode = .longest ∧ actual = fillMissing trial i 0 xs) ∧
    Delivered keyed actual (i < minInput xs)

def ForInputs (keyed : Bool) (mode : Mode) (trial : Trial) (xs : Inputs) : Prop :=
  let cs := columns trial 0 xs
  let n := answerRows mode xs
  Eligible xs ∧ Prepared keyed mode trial xs.length ∧
    cs.map Column.items = xs ∧ cs.map Column.padding = expected trial xs.length ∧
    (∀ i, i < n → RowChecked keyed mode trial xs i) ∧
    (request mode cs n).1.verdict = finalAnswer mode xs ∧
    (request mode cs n).2 = .finished ∧
    (finalAnswer mode xs = .done → CheckedPair .undef true) ∧
    (∀ k, Zip.Dense.after mode cs (n + 1 + k) = .finished)

theorem observes {keyed mode trial xs} (allowed : Eligible xs)
    (ready : Prepared keyed mode trial xs.length) : ForInputs keyed mode trial xs := by
  let cs := columns trial 0 xs
  have bounds := limits trial 0 xs
  have count : answerRows mode xs = rounds mode cs := by
    rw [rounds,show cs = columns trial 0 xs from rfl,bounds.1,bounds.2]; rfl
  have result : Zip.Dense.ending mode cs = finalAnswer mode xs := by
    rw [Zip.Dense.ending,show cs = columns trial 0 xs from rfl,bounds.1,bounds.2]; rfl
  have endFact := Zip.Dense.completed mode cs
  rw [← count,result] at endFact
  refine ⟨allowed,ready,original _ _ _,actual_pads _ _,?_,endFact.1,endFact.2,
    fun _ => pair_checked (non_string 0 true).2.2 true,?_⟩
  · intro i early
    have within := early
    rw [count] at within
    have step := Zip.Dense.advanced within
    have eq : i < minInput xs → cs.map (Zip.Dense.read i) = direct i xs :=
      fun h => before trial (by rw [bounds.1]; exact h)
    have small : (cs.map (Zip.Dense.read i)).length ≤ 3 := by
      rw [List.length_map,show cs = columns trial 0 xs from rfl,width]
      exact allowed.1
    refine ⟨step.1,step.2,fun recs => Zip.Dense.row recs (Zip.Dense.emits within),eq,?_,
      deliver (layout keyed small) ?_⟩
    · intro late
      refine ⟨?_,projection _ _ _ _⟩
      by_cases longest : mode = .longest
      · exact longest
      rw [answerRows,ite_eq_right longest] at early
      exact False.elim (Nat.not_lt_of_ge late early)
    · intro early
      rw [eq early]
      exact plain_values allowed
  · intro k
    rw [count]
    exact Zip.Dense.remains_finished _ _ _

end JsProof.Test262.IteratorZipBasic
