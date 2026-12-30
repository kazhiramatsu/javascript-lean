import ObjectIntlTagAliasGrammar
import ObjectIntlUnicodeKeysCanonical

/-!
Unicode TR35 Annex C, CLDR 48 common/bcp47 and supplementalMetadata.
The reference helper uses its own frozen data, notably a different EST
alias. The multi-target LUD mapping keeps all five choices in order.
The profile requires use of the first listed subdivision in this one case.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TagAlias
open Values (Text)
open TagOrder (Parts)
open Options (ascii)

inductive Data where
  | cldr48
  | helper
  deriving DecidableEq, Repr, Lean.ToExpr

def replacements (sub : Text) : List Text :=
  if sub = ascii "no23" then [ascii "no50"]
  else if sub = ascii "cn11" then [ascii "cnbj"]
  else if sub = ascii "cz10a" then [ascii "cz110"]
  else if sub = ascii "fra" ∨ sub = ascii "frg" then [ascii "frges"]
  else if sub = ascii "lud" then ["lucl","ludi","lurd","luvd","luwi"].map ascii
  else []

def subdivision (s : Text) : Option Text :=
  match (replacements s).head? with
  | some first => some first
  | none =>
    if Canonical.admitted s (["no50","cnbj","cz110","frges","lucl"].map ascii) then some s
    else none

def zone (d : Data) (s : Text) : Option Text :=
  if s = ascii "cnckg" then some (ascii "cnsha")
  else if s = ascii "eire" then some (ascii "iedub")
  else if s = ascii "est" then some (ascii (if d = .helper then "utcw05" else "papty"))
  else if s = ascii "gmt0" then some (ascii "gmt")
  else if s = ascii "uct" ∨ s = ascii "zulu" then some (ascii "utc")
  else if Canonical.admitted s (["cnsha","iedub","papty","gmt","utc","utcw05"].map ascii)
    then some s
  else none

def calendar (vs : Parts) : Option Parts :=
  if vs = [ascii "ethiopic",ascii "amete",ascii "alem"] then some [ascii "ethioaa"]
  else if vs = [ascii "islamicc"] then some [ascii "islamic",ascii "civil"]
  else if vs = [ascii "ethioaa"] ∨ vs = [ascii "islamic",ascii "civil"] then some vs
  else none

def unit (d : Data) (k v : Text) : Option Parts := do
  if v = ascii "true" then return []
  if v = ascii "yes" then
    let checked := UnicodeKeys.keep k v
    return if checked = [] then [] else [checked]
  if k = ascii "tz" then return [← zone d v]
  if k = ascii "rg" ∨ k = ascii "sd" then return [← subdivision v]
  if k = ascii "ks" then
    if v = ascii "primary" ∨ v = ascii "level1" then return [ascii "level1"]
    if v = ascii "tertiary" ∨ v = ascii "level3" then return [ascii "level3"]
  if k = ascii "ms" ∧ (v = ascii "imperial" ∨ v = ascii "uksystem") then return [ascii "uksystem"]
  none

def keyword (d : Data) (k : Text) (vs : Parts) : Option Parts :=
  match vs with
  | [] => some []
  | _ =>
    if k = ascii "ca" then calendar vs else
    match vs with
    | [v] => unit d k v
    | _ => none

def rules (d : Data) : TagOrder.Rules where
  keyword := keyword d

def applied := resolve (rules .cldr48)

theorem differing :
    zone .helper (ascii "est") = some (ascii "utcw05") ∧
    zone .cldr48 (ascii "est") = some (ascii "papty") ∧
    zone .helper (ascii "est") ≠ zone .cldr48 (ascii "est") :=
  ⟨rfl,rfl,by decide⟩

theorem chosen {s first others} (ws : replacements s = first :: others) :
    subdivision s = some first := by rw [subdivision,ws];rfl

theorem lu :
    subdivision (ascii "lud") = some (ascii "lucl") ∧
    (replacements (ascii "lud")).length = 5 := ⟨rfl,rfl⟩

theorem yes (d : Data) (k : Text) :
    unit d k (ascii "yes") =
      some (if UnicodeKeys.yesAlias k then [] else [ascii "yes"]) := by
  rw [unit]
  dsimp only
  unfold UnicodeKeys.keep UnicodeKeys.role
  cases UnicodeKeys.yesAlias k <;> rfl

end JsProof.Objects.Intl.TagAlias
