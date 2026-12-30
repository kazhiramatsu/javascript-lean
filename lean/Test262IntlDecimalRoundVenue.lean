import Test262IntlDecimalRoundInputs
import Test262IntlDecimalRoundRead

/-!
The data parameter is per call, locale and numbering system. Every numbering system needs a participating locale. No fixture can pass by skipping every row. The calibrated literals come from Numbers, not from the comparison table.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDecimalRound
open Values Objects


open Intl.Round (Alphabet Eligible Affix Settings Output Formatted rendered captures sample build)
open Intl.Digits.Access (literal)

inductive Locale where
  | defaultLocale | ar | de | th | ja
  deriving Repr, Lean.ToExpr

def locales : List Locale := [.defaultLocale,.ar,.de,.th,.ja]

structure Environment where
  available : Locale → Alphabet → Bool
  parts : Locale → Alphabet → Bool → Affix

structure Required (e : Environment) : Prop where
  active : ∀ a, ∃ k ∈ locales, e.available k a = true
  patterns : ∀ k a, e.available k a = true → ∀ negative, Eligible a (e.parts k a negative)

def Suite.resolve (p : Suite) := Intl.Round.resolve (literal (entries p.options))

structure FormattedData (o : Settings) (p : Suite) (a : Alphabet) (parts : Bool → Affix) : Prop where
  pair : ∀ sign, ∃ out, Formatted o (sample sign) out ∧
    captures a (rendered a parts out) = some (parts sign)
  values : ∀ kv ∈ p.rows, ∃ out, Formatted o kv.1 out ∧ out.code = kv.2 ∧
    rendered a parts out = build a parts kv.2

inductive Visit (o : Settings) (p : Suite) (e : Environment) (k : Locale) (a : Alphabet) : Prop where
  | skipped (notSelected : e.available k a = false)
  | exercised (selected : e.available k a = true)
      (checked : FormattedData o p a (e.parts k a))

structure Compared (p : Suite) (s : Settings) : Prop where
  calibration : ∀ neg, Intl.Round.calibration s neg = true
  rows : p.rows ≠ []
  all : ∀ kv ∈ p.rows, Intl.Round.check s kv.1 kv.2 = true

theorem exercise {p s} (ok : Compared p s) (e : Environment) (support : Required e) (k a)
    (selected : e.available k a = true) : FormattedData s p a (e.parts k a) := by
  refine ⟨fun neg => Intl.Round.calibrates (ok.calibration neg) _ _ (support.patterns k a selected neg),?_⟩
  intro kv present
  obtain ⟨out,derived,eq,all⟩ := Intl.Round.matches_helper (ok.all kv present)
  exact ⟨out,derived,eq,all _ _⟩

theorem visited {p s} (ok : Compared p s) (e : Environment) (support : Required e) (k a) :
    Visit s p e k a := by
  cases hit : e.available k a with
  | false => exact .skipped hit
  | true => exact .exercised hit (exercise ok e support k a hit)

theorem exercised {p s} (ok : Compared p s) (e : Environment) (support : Required e) (a) :
    ∃ k ∈ locales, e.available k a = true ∧ FormattedData s p a (e.parts k a) := by
  obtain ⟨k,mem,yes⟩ := support.active a
  exact ⟨k,mem,yes,exercise ok e support k a yes⟩

end JsProof.Test262.IntlDecimalRound
