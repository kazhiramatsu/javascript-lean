import Test262IntlDigitOptionsValues

/-!
A type error and a range error leave distinct completions. A range
error is a new object whose prototype is the one installed in the
constructor realm. Normal completion returns the allocated instance.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDigitOptions
open Values Objects


open Intl
open Intl.Digits (Input Limits Parts Reason check)
open Intl.Digits.Access (Entries literal)
open Intl.Locales (text)

def Returned (arg : LocalesArg) (xs : Entries) :=
  ∃ a parts, Constructed arg xs .decimal a (.ok parts) ∧
    execute arg xs .decimal = some (.normal (.object 14),before arg xs)

def failure (error : Bool) (h : GeneratorMeta.Store) : Outcome Unit Objects.Value :=
  if error then (.typeError,h) else LocaleEntry.range 11 h

def Failed (arg : LocalesArg) (xs : Entries) (kind : Bool) :=
  ∃ a reason, Constructed arg xs .decimal a (.error reason) ∧ reason.typeError = kind ∧
    execute arg xs .decimal = some (failure kind (before arg xs))

theorem returned (arg : LocalesArg) {xs} (ok : normal xs = true) : Returned arg xs := by
  rw [normal] at ok
  cases step : Digits.Access.read (literal xs) with
  | none => rw [step] at ok; cases ok
  | some a =>
    rw [step] at ok
    dsimp only at ok
    cases result : check a .decimal with
    | ok p =>
      have proof := constructed arg step result
      exact ⟨a,p,proof,proof.run⟩
    | error r => rw [result] at ok; cases ok

theorem failed (arg : LocalesArg) {xs kind} (ok : abrupt xs kind = true) : Failed arg xs kind := by
  rw [abrupt] at ok
  cases step : Digits.Access.read (literal xs) with
  | none => rw [step] at ok; cases ok
  | some a =>
    rw [step] at ok
    dsimp only at ok
    cases result : check a .decimal with
    | ok p => rw [result] at ok; cases ok
    | error r =>
      rw [result] at ok
      have eq : r.typeError = kind := of_decide_eq_true ok
      have proof := constructed arg step result
      refine ⟨a,r,proof,eq,?_⟩
      rw [proof.run,← eq]
      cases r <;> rfl

end JsProof.Test262.IntlDigitOptions
