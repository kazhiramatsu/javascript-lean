import Test262IntlLanguageTagsLoop
import ObjectIntlLanguageEntry
import ObjectIntlLocaleCases
import ObjectIntlTrials

/-!
The 52 language strings supplied by the pinned testIntl.js helper.
The helper's own boolean test is a harness contract. Its output table
is independently checked for grammar contradictions and ordered array
access. The same checks accept explicit arrays of other bad strings.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLanguageTags
open Values Objects


open Intl.Locales (text malformed Invalid invalid Promoted ArrayFails)
open Intl.Options (ascii every Each each)
open Intl.LocaleEntry (RangeFailure)
open ArrayCallback.Dense (buffer)

def table : List Text :=
  [ascii "", ascii "i", ascii "x", ascii "u",
   ascii "419", ascii "u-nu-latn-cu-bob", ascii "hans-cmn-cn", ascii "cmn-hans-cn-u-u",
   ascii "cmn-hans-cn-t-u-ca-u", ascii "de-gregory-gregory", ascii "*", ascii "de-*",
   [20013,25991], [101,110,45,223], [305,100], ascii "es-Latn-latn",
   ascii "pl-PL-pl", ascii "u-ca-gregory", ascii "de-1996-1996", ascii "pt-u-ca-gregory-u-nu-latn",
   ascii "no-nyn", ascii "i-klingon", ascii "zh-hak-CN", ascii "sgn-ils",
   ascii "x-foo", ascii "x-en-US-12345", ascii "x-12345-12345-en-US", ascii "x-en-US-12345-12345",
   ascii "x-en-u-foo", ascii "x-en-u-foo-u-bar", ascii "x-u-foo", ascii "de_DE",
   ascii "DE_de", ascii "cmn_Hans", ascii "cmn-hans_cn", ascii "es_419",
   ascii "es-419-u-nu-latn-cu_bob", ascii "i_klingon", ascii "cmn-hans-cn-t-ca-u-ca-x_t-u", ascii "enochian_enochian",
   ascii "de-gregory_u-ca-gregory", [101,110,0], ascii " en", ascii "en ",
   ascii "it-IT-Latn", ascii "de-u", ascii "de-u-", ascii "de-u-ca-",
   ascii "de-u-ca-gregory-", ascii "si-x", ascii "x-", ascii "x-y-"]

def values (tags : List Text) := tags.map text
def check : Objects.Value → Bool
  | .primitive (.text s) => malformed s
  | _ => false

structure Denied (v : Objects.Value) : Prop where
  structureError : ∃ s, v = text s ∧ Invalid s
  direct : ∀ s, v = text s → RangeFailure s
  canonical : ∀ s, v = text s → Promoted s
  wrapped : ArrayFails [v] .range

theorem denied (v : Objects.Value) (ok : check v = true) : Denied v := by
  cases v with
  | object => cases ok
  | symbol => cases ok
  | primitive d =>
    cases d <;> try contradiction
    case text s =>
      have bad : malformed s = true := ok
      refine ⟨⟨s,rfl,invalid bad⟩,?_,?_,(invalid bad).one⟩
      · intro x eq
        cases eq
        exact Intl.LocaleEntry.rejected bad
      · intro x eq
        cases eq
        exact (invalid bad).direct

structure Verified (tags : List Text) : Prop where
  forEach : Each (values tags) check Denied
  forOf : ∀ sym, Intl.Options.Trials.Input sym (values tags)
  indexed : ∀ {S : Type} (call : Calls S) {a p} {h : Heap S},
    h.node a = some (buffer p (values tags)) →
    Indexed call h a (values tags).length Denied 0 (values tags)

theorem verifiedList {tags : List Text} (ok : every (values tags) check = true) : Verified tags := by
  have rows := each ok denied
  rw [every,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨rows,fun sym => Intl.Options.Trials.materialized sym _ ok.1.2,?_⟩
  intro S call a p h hit
  exact iterate call hit ok.1.2 (ArrayCallback.Dense.start _) ok.2 denied

theorem checked : Verified table := verifiedList (by rfl)
theorem count : table.length = 52 := rfl

end JsProof.Test262.IntlLanguageTags
