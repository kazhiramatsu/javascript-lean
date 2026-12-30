import ObjectIntlLanguageIdLocale

/-!
The short-circuit and conditional expressions that construct expectations
are evaluated separately from UpdateLanguageId. Preserve the two negative
loops and the nested order of all option trials.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlLanguageId
open Values Objects


open Intl.LanguageId (Input Trial Expected)
open Intl.Options (ascii)
abbrev Piece := Input × Option Text
inductive Program where
  | twice (tag language expected : Text)
  | absentLanguage (base us : Text)
  | absentScript (base dk cyrl : Text)
  | languages (good : Piece) (others : List Input)
  | scripts (xs : List Piece)
  | regions (xs : List Piece)
  deriving Lean.ToExpr, Repr, DecidableEq

def defaultTo (v : Option Text) (alternate : Text) :=
  match v with
  | some label => if Properties.truthy (Intl.Preference.str label) then label else alternate
  | none => alternate

def scriptLabel (v : Option Text) (fallback : Text) :=
  match v with
  | some label => if Properties.truthy (Intl.Preference.str label)
    then ascii "en-" ++ label else fallback
  | none => fallback

def updatedLanguage (x : Piece) : List Trial :=
  let label := defaultTo x.2 (ascii "en")
  [⟨.language,ascii "en",x.1,.tag label⟩,
   ⟨.language,ascii "en-US",x.1,.tag (label ++ ascii "-US")⟩,
   ⟨.language,ascii "en-els",x.1,.range⟩]

def invalidLanguage (x : Input) : List Trial :=
  ["en","en-US","en-els"].map fun tag => ⟨.language,ascii tag,x,.range⟩

def updatedScript (x : Piece) : List Trial :=
  let label := scriptLabel x.2 (ascii "en")
  [⟨.script,ascii "en",x.1,.tag label⟩,
   ⟨.script,ascii "en-DK",x.1,.tag (label ++ ascii "-DK")⟩,
   ⟨.script,ascii "en-Cyrl",x.1,.tag (scriptLabel x.2 (ascii "en-Cyrl"))⟩]

def updatedRegion (x : Piece) : List Trial :=
  let plain := defaultTo x.2 (ascii "en")
  let us := defaultTo x.2 (ascii "en-US")
  let calendar := ascii "-u-ca-gregory"
  [⟨.region,ascii "en",x.1,.tag plain⟩,⟨.region,ascii "en-US",x.1,.tag us⟩,
   ⟨.region,ascii "en-u-ca-gregory",x.1,.tag (plain ++ calendar)⟩,
   ⟨.region,ascii "en-US-u-ca-gregory",x.1,.tag (us ++ calendar)⟩]

def Program.rows : Program → List Trial
  | .twice tag lang expected => [⟨.language,tag,.text lang,.tag expected⟩]
  | .absentLanguage x y =>
    [⟨.language,ascii "en",.missing,.tag x⟩,
     ⟨.language,ascii "en-US",.missing,.tag y⟩,
     ⟨.language,ascii "en-els",.missing,.range⟩]
  | .absentScript x y z =>
    [⟨.script,ascii "en",.missing,.tag x⟩,⟨.script,ascii "en-DK",.missing,.tag y⟩,
     ⟨.script,ascii "en-Cyrl",.missing,.tag z⟩]
  | .languages x xs => updatedLanguage x ++ xs.flatMap invalidLanguage
  | .scripts xs => xs.flatMap updatedScript
  | .regions xs => xs.flatMap updatedRegion

def Program.count : Program → Nat
  | .twice .. => 1
  | .absentLanguage .. | .absentScript .. => 3
  | .languages .. | .scripts .. => 15
  | .regions .. => 16
end JsProof.Test262.IntlLanguageId
