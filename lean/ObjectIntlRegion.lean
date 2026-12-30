import ObjectIntlInfoRecords

/-!
ECMA-402 (2026) §§15.5.7–13. RegionPreference first
honors a syntactic region, then subdivision, likely subtags, and
world. A recognized rg may override that answer when the lookup data
is available. The Unicode Week Data path has a separate validity gate.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Region
open Values (Text)
open Options (ascii)
open Info (Week Cycle Day fallback)
inductive ServicePart where
  | calendar | hours | week
  deriving Repr, Lean.ToExpr, DecidableEq

structure Key where
  language : Text
  region : Text
  deriving Repr, Lean.ToExpr, DecidableEq

structure Locale where
  language : Text
  explicit : Option Text
  subdivision : Option Text
  valid : Bool
  overrideRegion : Option Text
  deriving Repr, Lean.ToExpr, DecidableEq

/-- Region columns of CLDR 49 likelySubtags.xml for our
accepted bare-language and subdivision candidates. -/
def likely : Text → Option Text
  | [101,110] => some (ascii "us")
  | [101,111] => some (ascii "001")
  | [116,104] => some (ascii "th")
  | [102,97] => some (ascii "ir")
  | [106,97] => some (ascii "jp")
  | [115,97] => some (ascii "in")
  | [112,115] => some (ascii "af")
  | [97,109] => some (ascii "et")
  | [98,110] => some (ascii "bd")
  | [101,108] => some (ascii "gr")
  | [102,105,108] => some (ascii "ph")
  | [104,105] => some (ascii "in")
  | [107,111] => some (ascii "kr")
  | [109,115] => some (ascii "my")
  | [117,114] => some (ascii "pk")
  | _ => none

def Locale.effective (s : ServicePart) (x : Locale) : Option Text :=
  if s = .week ∧ !x.valid then none else x.subdivision

def Locale.preferred (s : ServicePart) (x : Locale) : Text :=
  x.explicit.getD ((x.effective s).getD ((likely x.language).getD (ascii "001")))

def Locale.plain (lang : Text) (region : Option Text) : Locale :=
  ⟨lang,region,none,true,none⟩

def Locale.request (s : ServicePart) (x : Locale) : Key :=
  ⟨x.language,x.overrideRegion.getD (x.preferred s)⟩

/-- Data keys retain the language, because time data can have
language-region preferences even with identical territory codes. -/
structure World where
  calendars : Key → Option (List Text)
  cycles : Key → Option (List Cycle)
  weeks : Key → Week

def World.has (d : World) (s : ServicePart) (k : Key) :=
  match s with
  | .calendar => (d.calendars k).isSome
  | .hours => (d.cycles k).isSome
  | .week => true

def World.choose (d : World) (s : ServicePart) (x : Locale) : Key :=
  match x.overrideRegion with
  | some r =>
    let o : Key := ⟨x.language,r⟩
    if d.has s o then o else ⟨x.language,x.preferred s⟩
  | none => ⟨x.language,x.preferred s⟩

def Available (d : World) (s : ServicePart) (x : Locale) :=
  ∀ r, x.overrideRegion = some r → d.has s ⟨x.language,r⟩ = true

theorem lookup {d : World} {s : ServicePart} {x : Locale} (ok : Available d s x) :
    d.choose s x = x.request s := by
  unfold World.choose Locale.request
  cases over : x.overrideRegion with
  | none => rfl
  | some r =>
    dsimp only
    rw [ok r over]; rfl

theorem unavailable {d : World} {s : ServicePart} {x : Locale} {r}
    (sub : x.overrideRegion = some r) (missing : d.has s ⟨x.language,r⟩ = false) :
    d.choose s x = ⟨x.language,x.preferred s⟩ := by
  rw [World.choose,sub]
  dsimp only
  rw [missing]; rfl

end JsProof.Objects.Intl.Region
