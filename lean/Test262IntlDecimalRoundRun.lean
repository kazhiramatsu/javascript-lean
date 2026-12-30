import Test262IntlDecimalRoundVenue
import Test262IntlConstructionRun

/-!
Read NumberFormat properties in normative order, resolve digit settings and check each helper row once independently of the 20 locale/number-system pairs. Reuse that result under arbitrary eligible locale data.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDecimalRound
open Values Objects


open Intl.Round (Settings Alphabet)
open Intl.Digits.Access (literal Walk)
set_option exponentiation.threshold 4096

def Suite.check (p : Suite) (s : Settings) :=
  !p.rows.isEmpty && Intl.Round.calibration s false && Intl.Round.calibration s true &&
  p.rows.all (fun kv => Intl.Round.check s kv.1 kv.2)

def Suite.verify (p : Suite) :=
  match p.resolve with
  | some s => p.check s
  | none => false

def verify (p : Program) := !p.groups.isEmpty && p.groups.all Suite.verify

structure Proven (p : Suite) (s : Settings) : Prop where
  reads : ∀ call, Walk call (Intl.Round.scene (entries p.options)) 1
    (literal (entries p.options)) (Intl.Options.names .number)
  resolved : Intl.Round.SettingsOf (literal (entries p.options)) s
  nonempty : p.rows ≠ []
  visits : ∀ e, Required e → ∀ k ∈ locales, ∀ a, Visit s p e k a
  coverage : ∀ e, Required e → ∀ a, ∃ k ∈ locales, e.available k a = true ∧
    FormattedData s p a (e.parts k a)

theorem checked {p s} (ok : Suite.check p s = true) : Compared p s := by
  rw [Suite.check,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Values.checked_all] at ok
  refine ⟨?_,?_,ok.2⟩
  · intro negative
    cases negative with
    | false => exact ok.1.1.2
    | true => exact ok.1.2
  · intro bad
    rw [bad] at ok
    cases ok.1.1.1

theorem proven {p} (ok : Suite.verify p = true) : ∃ s, Proven p s := by
  unfold Suite.verify at ok
  split at ok
  next s hit =>
    have all := checked ok
    exact ⟨_,Intl.Round.gets _,Intl.Round.configured hit,all.rows,
      fun e sup k _ => visited all e sup k,exercised all⟩
  next => contradiction

structure Passed (p : Program) : Prop where
  service : IntlConstruction.Selected .number (IntlConstruction.initial .number)
  literal : ∀ neg, NumericText.toNumber (Intl.Round.sample neg) = some (number neg) ∧
    NumberText.spelling (number neg) = Intl.Round.sample neg
  nonempty : p.groups ≠ []
  groups : ∀ t ∈ p.groups, ∃ s, Proven t s

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Values.checked_all] at ok
  refine ⟨IntlConstruction.selected (by rfl),displayed,?_,fun t mem => proven (ok.2 t mem)⟩
  intro bad
  rw [bad] at ok
  cases ok.1

end JsProof.Test262.IntlDecimalRound
