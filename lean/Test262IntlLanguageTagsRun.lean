import Test262IntlLanguageTagsSite
import Test262IntlLanguageTagsRead

/-!
Script-level statements for the three traversal modes. Iteration over
the helper table is shared, while array literals are checked from the
source. No result depends on which installed locales the host supports.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLanguageTags
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Locales (excluded text Fails)
open Intl.LocaleEntry (TypeFailure)
open IntlConstruction (roster)

def valid : Program → Bool
  | .localeTypes rs => !rs.isEmpty && rs.all (fun r => excluded r.subject)
  | .localeList ts | .roster (some ts) => Intl.Options.every (values ts) check
  | .displayNull | .localeTable | .canonical | .roster none => true

def verify (helper : Bool) (p : Program) := decide (p.helper = helper) && valid p

inductive Observed : Program → Prop where
  | types {items} : Entered .locale → items.isEmpty = false →
      (∀ r ∈ items, TypeFailure r) →
      (∀ k, Symbols.Constant.id k ≠ Symbols.firstFree) → Observed (.localeTypes items)
  | display : Entered .display → Fails .nullValue .type → Observed .displayNull
  | tags {ts} : Entered .locale → Verified ts → Observed (.localeList ts)
  | helper : Entered .locale → TypeFailure (.nullOptions Intl.Locales.english) →
      Verified table → Observed .localeTable
  | canonical : Static → Verified table → Observed .canonical
  | roster {xs} : (∀ s ∈ IntlConstruction.roster, Entered s) →
      Verified (xs.getD table) → Observed (.roster xs)

theorem observed {p : Program} (ok : valid p = true) : Observed p := by
  cases p with
  | localeTypes rs =>
    rw [valid,Bool.and_eq_true,Bool.not_eq_true'] at ok
    exact .types locale ok.1 (fun r mem =>
      Intl.LocaleEntry.wrong ((Values.checked_all _ _).mp ok.2 r mem))
      (fun k => Symbols.fresh_distinct k _ (Nat.le_refl _))
  | displayNull => exact .display display (.null (fun _ _ => rfl))
  | localeList _ => exact .tags locale (verifiedList ok)
  | localeTable => exact .helper locale (Intl.LocaleEntry.null rfl) checked
  | canonical => exact .canonical available checked
  | roster xs =>
    refine .roster member ?_
    cases xs with
    | none => exact checked
    | some ts => exact verifiedList ok

def Passed (helpers : Bool) (p : Program) := p.helper = helpers ∧ Observed p

theorem verified {helpers p} (ok : verify helpers p = true) : Passed helpers p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1,observed ok.2⟩

end JsProof.Test262.IntlLanguageTags
