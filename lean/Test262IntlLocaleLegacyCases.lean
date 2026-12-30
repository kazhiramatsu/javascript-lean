import ObjectIntlLocaleLegacyAlias

/-!
Bind all constructor errors, the five base checks, the private suffix
slice and every expanded invocation. A duplicate must fail before a
language alias can absorb one copy.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLocaleLegacy
open Values Objects


open Intl.LocaleLegacy
open Intl.LocaleLikely (Agrees sample)
open Intl.Options (ascii)

def early := ["en-GB-oed","i-ami","i-bnn","i-default","i-enochian","i-hak","i-klingon","i-lux","i-mingo","i-navajo","i-pwn","i-tao","i-tay","i-tsu","sgn-BE-FR","sgn-BE-NL","sgn-CH-DE"]
def late := ["no-bok","no-nyn","zh-min","zh-min-nan"]
def regular : List Row := [
  ⟨⟨⟨"art",none,none⟩,"-lojban"⟩,"jbo",some "jbo-Latn-001"⟩,
  ⟨⟨⟨"cel",none,none⟩,"-gaulish"⟩,"xtg",none⟩,
  ⟨⟨⟨"zh",none,none⟩,"-guoyu"⟩,"zh",some "zh-Hans-CN"⟩,
  ⟨⟨⟨"zh",none,none⟩,"-hakka"⟩,"hak",some "hak-Hans-CN"⟩,
  ⟨⟨⟨"zh",none,none⟩,"-xiang"⟩,"hsn",some "hsn-Hans-CN"⟩]
def extras := ["fonipa","a-not-assigned","u-attr","u-co","u-co-phonebk","x-private"]

inductive Program where
  | exercise
  deriving DecidableEq, Repr, Lean.ToExpr

def Program.tags : Program → List Row
  | .exercise => regular

def eligible (r : Row) := r.ready && recognized r && extras.all (extension r)
def verify (p : Program) :=
  early.all (fun s => Intl.Locales.malformed (ascii s)) &&
    p.tags.all eligible && late.all (fun s => Intl.Locales.malformed (ascii s))

structure Completed (r : Row) : Prop where
  canonical : normalize (ascii r.input.text) = some (ascii r.ordinary)
  slicedMax : strip (ascii (r.large ++ "-x-0")) = ascii r.large
  slicedMin : strip (ascii (r.ordinary ++ "-x-0")) = ascii r.ordinary
  witness : Agrees sample r.start
  chain : ∀ d, Agrees d r.start → Basic d r
  additional : ∀ d, Agrees d r.start → ∀ v ∈ extras,
    normalize (ascii (extraTag r v).name) = some (withSuffix v r.ordinary) ∧
    (∀ (S : Type) p (h : Heap S), Intl.LocaleDirection.Prepared (extraTag r v) p h) ∧
    projection d r.start v = projectedAnswer r d v

theorem finish {r : Row} (ok : eligible r = true) : Completed r := by
  rw [eligible,Bool.and_eq_true,Bool.and_eq_true,recognized,
    Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq,
    checked_all] at ok
  obtain ⟨⟨ready,⟨⟨canonical,privNormal⟩,privLarge⟩⟩,all⟩ := ok
  refine ⟨canonical,?_,?_,Intl.LocaleLikely.consistent _,fun _ usingData => basic ready usingData,?_⟩
  · rw [privLarge,private_removed]
  · rw [privNormal,private_removed]
  · intro d accepts v hit
    have caseOk := all v hit
    have norm := derived caseOk
    rw [extension,Bool.and_eq_true] at caseOk
    have facts := extra caseOk.1 (basic ready accepts)
    exact ⟨norm,facts.1,facts.2.2⟩

structure Passed (p : Program) : Prop where
  irregular : ∀ tag ∈ early, Intl.LocaleEntry.RangeFailure (ascii tag)
  validated : ∀ r ∈ p.tags, Completed r
  extlang : ∀ tag ∈ late, Intl.LocaleEntry.RangeFailure (ascii tag)

theorem verified {p} (ok : verify p = true) : Passed p := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,checked_all,checked_all,checked_all] at ok
  exact ⟨fun _ hit => Intl.LocaleEntry.rejected (ok.1.1 _ hit),
    fun _ hit => finish (ok.1.2 _ hit),fun _ hit => Intl.LocaleEntry.rejected (ok.2 _ hit)⟩

end JsProof.Test262.IntlLocaleLegacy
