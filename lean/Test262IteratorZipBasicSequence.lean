import Test262IteratorZipBasicOptions
import Test262IteratorZipBasicDelivery

/-!
Compare each actual row with both independent projections used by
the pinned helper. Before the minimum, the helper reads input[i]
without a padding callback. Later the source checks the length and
invokes its separately parsed expected callback only for exhausted
arrays.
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
open Iteration.Zip.Dense (minimum maximum present)

abbrev Inputs := List (List V)

def columns (trial : Trial) (j : Nat) : Inputs → List Column
  | [] => []
  | vs::rest => ⟨j,vs,callback j trial.callback⟩ :: columns trial (j+1) rest

/-- The plain array.map in assertZipped or Object.values in assertZippedKeyed. -/
def direct (i : Nat) (xs : Inputs) : List V :=
  xs.map fun vs => (atColumn vs i).getD .undef

/-- The extra loop in longest mode. -/
def fillMissing (trial : Trial) (i j : Nat) : Inputs → List V
  | [] => []
  | vs::rest =>
    let item := if i < vs.length then (atColumn vs i).getD .undef else callback j trial.callback
    item :: fillMissing trial i (j+1) rest

theorem original (trial : Trial) (j : Nat) (xs : Inputs) :
    (columns trial j xs).map Column.items = xs := by
  induction xs generalizing j with
  | nil => rfl
  | cons v xs ih => exact congrArg (List.cons v) (ih (j+1))

theorem width (trial : Trial) (j : Nat) (xs : Inputs) :
    (columns trial j xs).length = xs.length := by
  have eq := congrArg List.length (original trial j xs)
  rw [List.length_map] at eq
  exact eq

private theorem pads (trial : Trial) (j : Nat) (xs : Inputs) :
    (columns trial j xs).map Column.padding =
      (List.range' j xs.length).map fun k => callback k trial.callback := by
  induction xs generalizing j with
  | nil => rfl
  | cons v xs ih => exact congrArg (List.cons (callback j trial.callback)) (ih (j+1))

theorem actual_pads (trial : Trial) (xs : Inputs) :
    (columns trial 0 xs).map Column.padding = expected trial xs.length := by
  rw [pads,expected,List.range_eq_range']

private theorem item {xs : List V} {i v} (atV : atColumn xs i = some v) : v ∈ xs := by
  induction xs generalizing i with
  | nil => cases atV
  | cons x xs ih =>
    cases i with
    | zero => cases atV; exact .head _
    | succ i => exact .tail _ (ih (i := i) atV)

def Eligible (xs : Inputs) := xs.length ≤ 3 ∧
  ∀ vs ∈ xs, vs.length ≤ Arrays.maxLength ∧ ∀ v ∈ vs, Checkable v

theorem plain_values {xs : Inputs} {i} (ok : Eligible xs) :
    ∀ v ∈ direct i xs, Checkable v := by
  have yes := ok.2
  clear ok
  induction xs with
  | nil => intro v h; cases h
  | cons xs tail ih =>
    intro v h
    cases h with
    | head =>
      change Checkable ((atColumn xs i).getD .undef)
      cases hit : atColumn xs i with
      | none => exact (non_string 0 true).2.2
      | some x => exact (yes _ (.head _)).2 _ (item hit)
    | tail _ rest => exact ih (fun _ h => yes _ (.tail _ h)) _ rest

private theorem plainAux {cs : List Column} {i}
    (live : cs.all (present i) = true) :
    cs.map (Zip.Dense.read i) = direct i (cs.map Column.items) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.all_cons,Bool.and_eq_true] at live
    refine congr (congrArg List.cons ?_) (ih live.2)
    change (atColumn c.items i).getD _ = (atColumn c.items i).getD _
    cases hit : atColumn c.items i with
    | none =>
      have no := live.1
      rw [present,hit] at no
      contradiction
    | some => rfl

theorem before (trial : Trial) {xs : Inputs} {i} (early : i < minimum (columns trial 0 xs)) :
    (columns trial 0 xs).map (Zip.Dense.read i) = direct i xs := by
  have ne : columns trial 0 xs ≠ [] := by
    intro eq
    rw [eq] at early
    exact Nat.not_lt_zero _ early
  have eq := plainAux ((Zip.Dense.all_iff ne).mpr early)
  rw [original] at eq
  exact eq

theorem projection (trial : Trial) (i j : Nat) (xs : Inputs) :
    (columns trial j xs).map (Zip.Dense.read i) = fillMissing trial i j xs := by
  induction xs generalizing j with
  | nil => rfl
  | cons vs xs ih =>
    rw [columns, List.map_cons, fillMissing, ih]
    apply congrArg (fun v => v :: fillMissing trial i (j+1) xs)
    let c : Column := ⟨j,vs,callback j trial.callback⟩
    by_cases small : i < vs.length
    · rw [ite_eq_left small]
      have hit : present i c = true := Zip.Dense.present_iff.mpr small
      change (atColumn vs i).isSome = true at hit
      change (atColumn vs i).getD _ = _
      cases val : atColumn vs i with
      | none => rw [val] at hit; contradiction
      | some => rfl
    · rw [ite_eq_right small]
      change (atColumn vs i).getD _ = _
      cases val : atColumn vs i with
      | none => rfl
      | some =>
        exfalso
        apply small
        apply Zip.Dense.present_iff (c := c) |>.mp
        change (atColumn vs i).isSome = true
        rw [val]; rfl

end JsProof.Test262.IteratorZipBasic
