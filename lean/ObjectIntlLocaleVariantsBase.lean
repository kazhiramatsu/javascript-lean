import ObjectIntlLocaleVariantsOptions
import ObjectIntlLocaleLegacyAlias

/-!
UpdateLanguageId canonicalizes on both sides of the overrides. This
finite CLDR 49 projection only uses simple, non-alias language, script
and region identifiers except cel + gaulish. The projection is applied
at execution; an unsupported identifier cannot serve as a negative test.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleVariants
open Values (Text)
open Options (ascii)
open Options.Record (Bag)
open LanguageId (Entry)
open Language (lower)
open LocaleLegacy (stable resolve join)

def covered (e : Entry) :=
  LocaleOptions.listed ["en","de","sv","fr","ja","und","xx","cel","xtg"] e.language &&
  e.script.all (LocaleOptions.listed ["latn","jpan"]) &&
  e.region.all (LocaleOptions.listed ["de","ca","us","jp","se"]) &&
  e.tail.all (LocaleOptions.listed ["1901","1996","1xyz","1234","abcde","12345678",
    "spanglis","oxendict","fonipa","gaulish","hepburn"])

def legal (e : Entry) :=
  Language.language e.language && e.script.all Language.script &&
  e.region.all Language.region && LocaleOptions.variants [] e.tail

def canonical (e : Entry) : Entry :=
  let ordered := stable e.tail
  match resolve e.language ordered with
  | none => {e with tail:=ordered}
  | some (primary,kept) => {e with language:=primary,tail:=kept}

/-- The fallback when the variants option is omitted is the entire old
variant sequence, even if script or region was changed. -/
def overrideBase (e : Entry) (b : Bag) : Entry := {
  language := ((find b .language).map (List.map lower)).getD e.language
  script := ((find b .script).map (List.map lower)).or e.script
  region := ((find b .region).map (List.map lower)).or e.region
  tail := ((find b .variants).map LocaleOptions.split).getD e.tail }

theorem retained {e b} (no : find b .variants = none) :
    (overrideBase e b).tail = e.tail := by
  change ((find b .variants).map LocaleOptions.split).getD e.tail = _
  rw [no]; rfl

theorem replaced (e) {b s} (yes : find b .variants = some s) :
    (overrideBase e b).tail = LocaleOptions.split s := by
  change ((find b .variants).map LocaleOptions.split).getD e.tail = _
  rw [yes]; rfl

def updateId (e : Entry) (b : Bag) : Option Entry :=
  let middle := overrideBase (canonical e) b
  if legal e && covered e && legal middle && covered middle
    then some (canonical middle)
    else none

structure Updated (e : Entry) (b : Bag) (out : Entry) : Prop where
  source : legal e = true
  known : covered e = true
  admitted : legal (overrideBase (canonical e) b) = true
  projected : covered (overrideBase (canonical e) b) = true
  unique : (overrideBase (canonical e) b).tail.Nodup
  applied : canonical (overrideBase (canonical e) b) = out

theorem updated {e b out} (h : updateId e b = some out) : Updated e b out := by
  unfold updateId at h
  dsimp only at h
  split at h
  next ok =>
    rw [Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true] at ok
    have fit := ok.1.2
    rw [legal,Bool.and_eq_true] at fit
    exact ⟨ok.1.1.1,ok.1.1.2,ok.1.2,ok.2,
      (LocaleOriginal.distinct (LocaleOptions.variants_iff.mp fit.2)).1,Option.some.inj h⟩
  next => contradiction

def suffix : List Text → Option Text
  | [] => none
  | w::ws => some (join (w::ws))

theorem suffix_none {ws} : suffix ws = none ↔ ws = [] := by
  cases ws with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | cons _ _ => exact ⟨fun bad => (by cases bad),fun bad => (by cases bad)⟩

end JsProof.Objects.Intl.LocaleVariants
