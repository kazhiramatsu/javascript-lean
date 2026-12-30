import Test262IntlFirstDayResult
import Test262IntlFirstDayInput

/-!
Prove three independent paths in the option case. The raw
primitive, the same input overriding WED and its uppercase string
all have to agree with the chosen observation. Id-only cases have
no options.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlFirstDay
open Values Objects


open Intl.Weekday
open Intl.Options (ascii)
open IntlLocaleRange (codec)

def upper (s : Text) := s.map Intl.Canonical.upper
def safe (s : Text) := decide (s.length ≤ 64) && s.all (fun c => decide (c ≤ 127)) && Strings.allowed s

def viaOption (f : Form) (v : Text) (want : Expected) :=
  match fromOption v with
  | some s => agrees f s want
  | none => false

def viaId (f : Form) (v : Text) (want : Expected) :=
  match parseId v with
  | some s => agrees f s want
  | none => false

def accepted (f : Form) (x : Trial) :=
  let s := x.source.raw
  safe s &&
  if f.useOption then
    viaOption f s x.result && (f.useWeek || (safe (upper s) && viaOption f (upper s) x.result))
  else
    decide (x.source.datum = .text s) && viaId f s x.result &&
      (f.useWeek || (safe (upper s) && viaId f (upper s) x.result))

def Override (f : Form) (v : Text) (want : Expected) :=
  ∃ s, Installed v s ∧ Observed f s want

def ById (f : Form) (v : Text) (want : Expected) :=
  ∃ s, parseId v = some s ∧ Observed f s want

structure Safe (s : Text) : Prop where
  small : s.length ≤ 64
  ascii : ∀ c ∈ s, c ≤ 127
  allowed : Strings.allowed s = true

theorem checked {s} (ok : safe s = true) : Safe s := by
  rw [safe,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,Values.checked_all] at ok
  exact ⟨ok.1.1,fun _ hit => of_decide_eq_true (ok.1.2 _ hit),ok.2⟩

theorem by_option {f v want} (ok : viaOption f v want = true) : Override f v want := by
  unfold viaOption at ok
  split at ok
  next s some => exact ⟨s,installed some,result ok⟩
  next => cases ok

theorem by_id {f v want} (ok : viaId f v want = true) : ById f v want := by
  unfold viaId at ok
  split at ok
  next s some => exact ⟨s,some,result ok⟩
  next => cases ok

def Paths (f : Form) (x : Trial) :=
  let s := x.source.raw
  Safe s ∧
  if f.useOption then
    OptionRead codec x.source.datum s ∧ Override f s x.result ∧
    (f.useWeek = false → OptionRead codec (.text (upper s)) (upper s) ∧ Override f (upper s) x.result)
  else
    x.source.datum = .text s ∧ ById f s x.result ∧
    (f.useWeek = false → Safe (upper s) ∧ ById f (upper s) x.result)

theorem paths {f x} (ok : accepted f x = true) : Paths f x := by
  dsimp only [accepted] at ok
  rw [Bool.and_eq_true] at ok
  have sx := checked ok.1
  refine ⟨sx,?_⟩
  have branch := ok.2
  split at branch
  next isOpt =>
    rw [ite_eq_left isOpt]
    rw [Bool.and_eq_true] at branch
    refine ⟨Input.converted sx.allowed,by_option branch.1,?_⟩
    intro readUpper
    have rest := branch.2
    rw [readUpper,Bool.false_or,Bool.and_eq_true] at rest
    exact ⟨Input.converted (i:=.text (upper x.source.raw)) (checked rest.1).allowed,by_option rest.2⟩
  next idOnly =>
    rw [ite_eq_right idOnly]
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at branch
    refine ⟨branch.1.1,by_id branch.1.2,?_⟩
    intro readUpper
    have rest := branch.2
    rw [readUpper,Bool.false_or,Bool.and_eq_true] at rest
    exact ⟨checked rest.1,by_id rest.2⟩

end JsProof.Test262.IntlFirstDay
