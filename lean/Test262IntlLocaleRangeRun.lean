import Test262IntlLocaleRangeRead
import Test262IntlLanguageTagsSite
import ObjectIntlLocaleValue

/-!
A for-of pass checks every dense cell and a separate string conversion
for the diagnostic argument. Both conversion paths preserve the option
state. A second property never lets a failed language override reach the
region check. The optional variants slot is an explicit edition boundary.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleRange
open Values Objects


open Intl.Locales (text Plain)
open Intl.LocaleOptions (check bag schedule oldSchedule Refused)
open IntlLanguageTags (Entered locale)

def valid : Program → Bool
  | .loop k xs => !xs.isEmpty && decide (xs.length ≤ Arrays.maxLength) && xs.all (check codec k)
  | .overrideTag a b _ => check codec .language (text a) && check codec .language (text b)

def verify (profile : Profile) (p : Program) := decide (p.profile = profile) && valid p

structure Trial (k : OptionKind) (v : Objects.Value) : Prop where
  before : Plain (ascii "en")
  current : Refused codec k v (bag k v) schedule
  legacy : k ≠ .variants → Refused codec k v (bag k v) oldSchedule
  message : k ≠ .collation → ∃ t, Strings.toText (Intl.LocaleOptions.ops codec)
    (Intl.LocaleOptions.home (bag k v)) v = some (.normal t,Intl.LocaleOptions.home (bag k v))
  fallback : v = .object 3 → Intl.LocaleOptions.StringFirst (bag k v)

theorem trial {k v} (bad : check codec k v = true) : Trial k v := by
  have rejected := Intl.LocaleOptions.literal bad
  obtain ⟨t,render,_⟩ := rejected.text
  exact ⟨⟨rfl,rfl⟩,rejected,fun ne => Intl.LocaleOptions.previous ne bad,
    fun _ => ⟨t,Strings.coerce_iff.mpr render⟩,fun _ => Intl.LocaleOptions.object_string _⟩

inductive Observed : Program → Prop where
  | loop {k xs} : xs.isEmpty = false →
      (∀ sym, Intl.Options.Trials.Input sym xs) → (∀ v ∈ xs, Trial k v) → Observed (.loop k xs)
  | pair {a b region} : Plain (ascii "nb") →
      Refused codec .language (text a) (bag .language (text a)) schedule →
      Refused codec .language (text b) ((bag .language (text b)).put
        Intl.LocaleOptions.Kind.region.key (.fresh (text region))) schedule →
      Observed (.overrideTag a b region)

theorem observed {p} (ok : valid p = true) : Observed p := by
  cases p with
  | loop k xs =>
    rw [valid,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
    exact .loop ok.1.1 (fun sym => Intl.Options.Trials.materialized sym _ ok.1.2)
      (fun v mem => trial ((Values.checked_all _ _).mp ok.2 v mem))
  | overrideTag a b region =>
    rw [valid,Bool.and_eq_true] at ok
    exact .pair ⟨rfl,rfl⟩ (Intl.LocaleOptions.literal ok.1)
      (Intl.LocaleOptions.unobserved (text region) ok.2)

def Passed (profile : Profile) (p : Program) :=
  p.profile = profile ∧ Entered .locale ∧ Observed p

theorem verified {profile p} (ok : verify profile p = true) : Passed profile p := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1,locale,observed ok.2⟩

end JsProof.Test262.IntlLocaleRange
