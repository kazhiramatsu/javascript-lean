import ObjectIteratorZipDense

/-!
The operational scan has a closed-form verdict, independent of
iteration order for the pure values. Events still distinguish strict
probing from ordinary stepping and retain exact cleanup order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Iteration.Zip
open Values
open Assignment.Closing (Hooks Closed close close_iff)
open Keyed.Constructor (Reason)

variable {S : Type}

namespace Dense

def active (i : Nat) (previous : List Nat) (xs : List Column) : Bool :=
  !previous.isEmpty || xs.any (present i)

def outcome (mode : Mode) (i : Nat) (previous : List Nat) (xs : List Column) : Verdict :=
  if active i previous xs then
    if mode = .longest ∨ xs.all (present i) = true then .row (xs.map (read i))
    else if mode = .strict then .mismatch else .done
  else .done

theorem probe_outcome (i : Nat) (xs : List Column) :
    (probe i xs).verdict = if xs.any (present i) then .mismatch else .done := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    rw [probe,List.any_cons]
    cases present i c
    · exact ih
    · rfl

private theorem added (previous : List Nat) (i : Nat) :
    (previous ++ [i]).isEmpty = false := by cases previous <;> rfl

private theorem scan_item (mode : Mode) (i : Nat) (previous : List Nat)
    (c : Column) (cs : List Column) (has : present i c = true)
    (ih : ∀ prev, (scan mode i prev cs).verdict = outcome mode i prev cs) :
    (scan mode i previous (c::cs)).verdict = outcome mode i previous (c::cs) := by
  cases mode <;> rw [scan] <;>
  simp only [Step.cons,ih,outcome,active,added,has,List.any_cons,List.all_cons,
    Bool.not_false,Bool.true_or,Bool.or_true,Bool.true_and,List.map_cons,↓reduceIte]
  all_goals cases cs.all (present i) <;> rfl

theorem scan_outcome (mode : Mode) (i : Nat) (previous : List Nat) (xs : List Column) :
    (scan mode i previous xs).verdict = outcome mode i previous xs := by
  induction xs generalizing previous with
  | nil =>
    cases previous with
    | nil => rfl
    | cons => cases mode <;> rfl
  | cons c cs ih =>
    cases has : present i c with
    | true => exact scan_item mode i previous c cs has ih
    | false =>
      have pad : read i c = c.padding := by
        rw [read]
        rw [present] at has
        cases obs : atColumn c.items i <;> rw [obs] at has
        · rfl
        · cases has
      cases mode with
      | shortest =>
        rw [scan]
        simp only [has, Bool.false_eq_true,↓reduceIte,outcome,List.all_cons,Bool.false_and]
        split <;> rfl
      | strict =>
        rw [scan]
        simp only [has, Bool.false_eq_true,↓reduceIte,outcome,List.all_cons,Bool.false_and,
          active,List.any_cons,Bool.false_or]
        cases previous with
        | nil =>
          simp only [List.isEmpty_nil,↓reduceIte,probe_outcome,Bool.not_true,Bool.false_or]
          split <;> rfl
        | cons => rfl
      | longest =>
        rw [scan]
        simp only [has, Bool.false_eq_true,↓reduceIte,Step.cons,ih,outcome,active,List.any_cons,
          List.map_cons,pad,Bool.false_or,true_or]
        cases (!previous.isEmpty || cs.any (present i)) <;> rfl

end Dense

end JsProof.Objects.Iteration.Zip
