import ObjectIntlLocaleLegacyChain
import ObjectIntlLocaleKind

/-!
CLDR 49 language aliases with variant matching across the entire variant
list. Validate, detect duplicates, then consume the matching variant. The
parser only admits the five grandfathered languages here. Other extensions
are the six fixed, already canonical suffixes.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LocaleLegacy
open Values (Text)
open Intl.Options (ascii)
open Language (parts variant)

def alias (l w : Text) : Option Text :=
  if l = ascii "art" ∧ w = ascii "lojban" then some (ascii "jbo")
  else if l = ascii "cel" ∧ w = ascii "gaulish" then some (ascii "xtg")
  else if l = ascii "zh" ∧ w = ascii "guoyu" then some (ascii "zh")
  else if l = ascii "zh" ∧ w = ascii "hakka" then some (ascii "hak")
  else if l = ascii "zh" ∧ w = ascii "xiang" then some (ascii "hsn")
  else none

def resolve (l : Text) : List Text → Option (Text × List Text)
  | [] => none
  | w::ws =>
    match alias l w with
    | some primary => some (primary,ws)
    | none => (resolve l ws).map fun (base,tail) => (base,w::tail)

def normalize (input : Text) : Option Text := do
  let (l,words) := parts input
  let variants := words.takeWhile variant
  let rest := words.dropWhile variant
  guard (Language.language l && !Language.rejected input)
  guard (LocaleOptions.variants [] variants)
  let (base,kept) ← resolve l (stable variants)
  return join (base :: (kept ++ rest))

theorem repeated {input : Text} (duplicate :
    LocaleOptions.variants [] ((parts input).2.takeWhile variant) = false) :
    normalize input = none := by
  unfold normalize
  cases p : parts input with
  | mk l words =>
    rw [p] at duplicate
    dsimp only at duplicate ⊢
    rw [duplicate]
    cases (Language.language l && !Language.rejected input) <;> rfl

def recognized (r : Row) :=
  decide (normalize (ascii r.input.text) = some (ascii r.ordinary)) &&
    decide (ascii ((r.ordinary ++ "-x-0")) = ascii r.ordinary ++ priv) &&
    decide (ascii ((r.large ++ "-x-0")) = ascii r.large ++ priv)

def extension (r : Row) (v : String) :=
  extraOk r v && decide (normalize (ascii (extraTag r v).name) =
    some (withSuffix v r.ordinary))

theorem derived {r v} (ok : extension r v = true) :
    normalize (ascii (extraTag r v).name) = some (withSuffix v r.ordinary) := by
  rw [extension,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ok.2

end JsProof.Objects.Intl.LocaleLegacy
