import ObjectIntlRegionScan
import ObjectIntlCanonicalTag

/-!
A closed no-alias sublanguage. Parse the language and region
separately from rg and sd, not by assuming that an assertion's
reference tag provides the desired locale. The single sd / rg
combination accepted here uses both keys exactly once.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Region
open Values (Text)
open Options (ascii)
open Canonical (upper)

def member (x : Text) (choices : List String) :=
  choices.any fun s => decide (x = ascii s)

def territory (x : Text) :=
  member x ["001","af","bd","ca","de","et","fr","gb","gr","in","ir","jp","kr","my",
    "ph","pk","sy","th","us"]

def validLanguage (l : Text) :=
  (likely l).isSome || member l ["fr","ku","ar","de","und"]

def subdivision (s : Text) :=
  member s ["th10","jp13","inka","irthr","gbeng","fridf","debe","afgh"]

def overridePart : Text → Option Text
  | [a,b,122,122,122,122] =>
    if territory [a,b] then some [a,b] else none
  | _ => none

structure Extensions where
  sd : Option Text
  rg : Option Text

def extensions : List Text → Option Extensions
  | [] => some ⟨none,none⟩
  | [[117],[114,103],r] => do return ⟨none,some (← overridePart r)⟩
  | [[117],[115,100],s] => do
    guard (subdivision s)
    return ⟨some s,none⟩
  | [[117],[115,100],s,[114,103],r] => do
    guard (subdivision s)
    return ⟨some s,some (← overridePart r)⟩
  | _ => none

def separator (v : Text) := (45 :: v)

def base (lang : Text) (region : Option Text) :=
  lang ++ match region with
  | none => []
  | some r => separator (r.map upper)

def suffix (u : Extensions) :=
  let sd := match u.sd with
    | none => []
    | some s => ascii "-sd-" ++ s
  let rg := match u.rg with
    | none => []
    | some r => ascii "-rg-" ++ r ++ ascii "zzzz"
  if sd.isEmpty && rg.isEmpty then [] else ascii "-u" ++ sd ++ rg

def decode (raw : Text) : Option Locale := do
  let (lang,tail) := Language.parts raw
  guard (validLanguage lang)
  let (region,rest) := match tail with
    | r::rs => if territory r then (some r,rs) else (none,tail)
    | [] => (none,[])
  let ext ← extensions rest
  guard (raw = base lang region ++ suffix ext)
  return ⟨lang,region,ext.sd.map (fun s => s.take 2),decide (ext.sd ≠ some (ascii "afgh")),ext.rg⟩

def expected (s : Text) : Option Key := do
  let x ← decode s
  let some r := x.explicit | none
  guard (x.subdivision.isNone && x.overrideRegion.isNone)
  return ⟨x.language,r⟩

def entry (raw guide : Text) : Option Pair := do
  let x ← decode raw
  guard ((likely x.language).isSome)
  return ⟨x,← expected guide⟩

end JsProof.Objects.Intl.Region
