import Test262IntlTransformRead
import ObjectIntlTransformDifference
import Test262IntlTagOrderRun

/-!
Record the number of successful transformations for which the literal
joined-field grammar would reject the input. Expose the contradiction for
every such row. All negative cases have both necessary-condition failures.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlTransform
open Values Objects


open Intl.Transform (reject successful Success invalid Invalid resolve)
open Intl.TagOrder (ordinary Entries)
open IntlTagOrder (fields)

def combinations (bases extras : List Text) : Pairs :=
  bases.flatMap fun s => extras.map fun x => (s ++ x,s ++ x)

def differences : Pairs → Nat
  | [] => 0
  | (x,_)::xs => (if Intl.Transform.reject .joined x then 1 else 0) + differences xs

def successfulRow (xy : Text × Text) := successful xy.1 xy.2

inductive Completed : Pairs → Nat → Prop where
  | done : Completed [] 0
  | noConflict : Success s t → Intl.Transform.reject .joined s = false →
      Completed xs n → Completed ((s,t)::xs) (0+n)
  | differ : Success s t → Intl.Transform.Required .separated s →
      (¬ Intl.Transform.Required .joined s) →
      Completed xs n → Completed ((s,t)::xs) (1+n)

inductive Rejected : List Text → Prop where
  | done : Rejected []
  | visit : Invalid s → Intl.TagAlias.Invoked resolve s .range →
      Rejected xs → Rejected (s::xs)

def verify (usesRFC : Bool) : Program → Bool
  | .table xs => usesRFC && decide (xs.length = 5) && ordinary (fields xs) &&
    decide ((fields xs).length ≤ Arrays.maxLength) && xs.all successfulRow &&
    decide (differences xs = 3)
  | .extend bases extras =>
    let xs := combinations bases extras
    usesRFC && decide (bases.length = 9 ∧ extras.length = 3) &&
      xs.all successfulRow && decide (differences xs = 19)
  | .invalid xs => !usesRFC && decide (xs.length = 27) && xs.all invalid

def Passed (usesRFC : Bool) : Program → Prop
  | .table xs => usesRFC = true ∧ xs.length = 5 ∧ Entries (fields xs) ∧ Completed xs 3
  | .extend bases extras => usesRFC = true ∧ (bases.length = 9 ∧ extras.length = 3) ∧
      Completed (combinations bases extras) 19
  | .invalid xs => usesRFC = false ∧ xs.length = 27 ∧ Rejected xs

theorem completed {xs : Pairs} (ok : xs.all successfulRow = true) :
    Completed xs (differences xs) := by
  induction xs with
  | nil => exact .done
  | cons pair xs ih =>
    obtain ⟨s,t⟩ := pair
    rw [List.all_cons,Bool.and_eq_true] at ok
    have result := Intl.Transform.success ok.1
    rw [differences]
    cases h : Intl.Transform.reject .joined s with
    | false => exact .noConflict result h (ih ok.2)
    | true =>
      have conflict := Intl.Transform.disagreement result h
      exact .differ result conflict.1 conflict.2 (ih ok.2)

theorem rejected {xs : List Text} (ok : xs.all invalid = true) : Rejected xs := by
  induction xs with
  | nil => exact .done
  | cons s xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨bad,called⟩ := Intl.Transform.failure ok.1
    exact .visit bad called (ih ok.2)

theorem verified {usesRFC p} (ok : verify usesRFC p = true) : Passed usesRFC p := by
  cases p with
  | table xs =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
      Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨⟨mode,n⟩,ordinary⟩,fits⟩,positive⟩,count⟩ := ok
    exact ⟨mode,n,Intl.TagOrder.entries ordinary fits,count ▸ completed positive⟩
  | extend bases extras =>
    dsimp only [verify] at ok
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
    obtain ⟨⟨⟨mode,size⟩,all⟩,count⟩ := ok
    exact ⟨mode,size,count ▸ completed all⟩
  | invalid xs =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
    exact ⟨ok.1.1,ok.1.2,rejected ok.2⟩

end JsProof.Test262.IntlTransform
