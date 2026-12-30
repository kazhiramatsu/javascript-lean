import Test262IntlDateStyleRead
import ObjectIntlDateStylePolicy
import Test262IntlDisplayRealm

/-!
Keep direct style observations separate from conditional component matching. Require non-vacuous rows and a numerical syntax supported by the decimal frontend.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDateStyle
open Values Objects


open Intl.DateStyle
open Intl.Options (ascii)
open Intl.NumericAbrupt (Every)

inductive Profile where
  | direct | pattern
  deriving Repr, Lean.ToExpr, DecidableEq

def profileOf (k : Field) := if k.direct then Profile.direct else .pattern

def bounded (k : Field) (x : Source) : Bool :=
  if k = .digits then
    match x.returned with
    | .primitive (.text t) => Intl.LocaleOptions.listed ["1","2","3","2.9","1.00001"] t
    | _ => true
  else true

def check (k : Field) (r : Row) :=
  bounded k r.arg && reading k r.arg r.observed

def verify (profile : Profile) (p : Program) :=
  IntlDisplay.available .dateTime && decide (p.items ≠ []) &&
    decide (profileOf p.key = profile) && p.items.all (check p.key)

theorem all {k xs} (ok : List.all xs (check k) = true) : Every (Checked k) xs := by
  induction xs with
  | nil => exact .done
  | cons x xs ih =>
    rw [List.all_cons,Bool.and_eq_true,check,Bool.and_eq_true] at ok
    exact .next (checked ok.1.2) (ih ok.2)

structure Passed (profile : Profile) (p : Program) : Prop where
  allocation : IntlDisplay.Instance .dateTime
  actual : p.items ≠ []
  route : profileOf p.key = profile
  unconditional : profile = .direct → p.key.direct = true
  results : Every (Checked p.key) p.items

theorem verified {profile p} (ok : verify profile p = true) : Passed profile p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  refine ⟨IntlDisplay.instanceOf ok.1.1.1,ok.1.1.2,ok.1.2,?_,all ok.2⟩
  intro direct
  have yes := ok.1.2.trans direct
  by_cases h : p.key.direct = true
  · exact h
  rw [profileOf,ite_eq_right h] at yes
  cases yes
end JsProof.Test262.IntlDateStyle
