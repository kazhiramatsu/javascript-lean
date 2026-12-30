import ObjectIntlTagOrderConsumed

/-!
Finite CLDR 48 language and territory rules. The primary, script and
territory are lowercased by Language.parts. The variant list is checked
before alias replacement. Correct casing is applied only at rendering.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TagOrder
open Values (Text)
open Options (ascii)
open Canonical (admitted)
open LanguageId (Entry)

def names := ["en","de","it","th","sl","zh","da","pt","es","uz","posix",
  "hi","aa","he","ro","cs","hy","hyw","hak","hsn","jbo","xtg","sv","und",
  "fr","sr","yi","id","ja","gss","ca"].map ascii
def scripts := ["latn","cyrl","hans","hani"].map ascii
def regions := ["gb","it","us","th","es","uz","cn","419","ca","de",
  "dk","me","ba","am","ru","no","cz","lu","fr"].map ascii
def variants := ["1996","1994","biske","rozaj","pinyin","pinyin2","stroke",
  "preeuro","cyrillic","direct","gregory","ekavsk","newfound","alalc97",
  "oxendict","fonipa","emodeng"].map ascii

def stable (e : Entry) :=
  admitted e.language names &&
    e.script.all (fun s => admitted s scripts) &&
    e.region.all (fun r => admitted r regions) &&
    e.tail.all (fun v => admitted v variants)

def code (s : Text) :=
  if s = ascii "aar" then ascii "aa"
  else if s = ascii "heb" then ascii "he"
  else if s = ascii "mo" then ascii "ro"
  else if s = ascii "ces" then ascii "cs"
  else if s = ascii "cmn" then ascii "zh"
  else if s = ascii "ji" then ascii "yi"
  else if s = ascii "in" then ascii "id"
  else s

def supplied (value : Option Text) (fallback : String) := value.or (some (ascii fallback))

def primary (x : Entry) : Entry :=
  if x.language = ascii "sh" then
    {x with language:=ascii "sr",script:=supplied x.script "latn"}
  else if x.language = ascii "cnr" then
    {x with language:=ascii "sr",region:=supplied x.region "me"}
  else if x.language = ascii "sgn" ∧ x.region = some (ascii "gr") then
    {x with language:=ascii "gss",region:=none}
  else {x with language:=code x.language}

def languageVariant (s value : Text) : Option Text :=
  if s = ascii "art" ∧ value = ascii "lojban" then some (ascii "jbo")
  else if s = ascii "cel" ∧ value = ascii "gaulish" then some (ascii "xtg")
  else if s = ascii "zh" ∧ value = ascii "guoyu" then some (ascii "zh")
  else if s = ascii "zh" ∧ value = ascii "hakka" then some (ascii "hak")
  else if s = ascii "zh" ∧ value = ascii "xiang" then some (ascii "hsn")
  else if s = ascii "hy" ∧ value = ascii "arevmda" then some (ascii "hyw")
  else if s = ascii "hy" ∧ value = ascii "arevela" then some (ascii "hy")
  else none

def variant (e : Entry) : Entry :=
  if e.tail = [ascii "hepburn",ascii "heploc"] then {e with tail:=[ascii "alalc97"]}
  else
    match e.tail with
    | [v] =>
      match languageVariant e.language v with
      | some l => {e with language:=l,tail:=[]}
      | none => e
    | _ => e

def territory (s : Text) := if s = ascii "dd" then ascii "de" else s

def canonicalBase (e : Entry) : Entry :=
  let t := variant (primary e)
  {t with region:=t.region.map territory}

def prepare (s : Text) :=
  let entry := LanguageId.parse s
  let (vs,extensions) := span Language.variant entry.tail
  ({entry with tail:=vs},extensions)

def literal (key : Text) (vs : Parts) :=
  if vs = [] then true
  else if key = ascii "ca" then decide (vs = [ascii "gregory"] ∨ vs = [ascii "chinese"] ∨
    vs = [ascii "buddhist"])
  else if key = ascii "nu" then decide (vs = [ascii "latn"] ∨ vs = [ascii "thai"] ∨
    vs = [ascii "hans"])
  else if key = ascii "co" then decide (vs = [ascii "search"] ∨ vs = [ascii "phonebk"])
  else if key = ascii "cu" then decide (vs = [ascii "eur"])
  else false

def rules : Rules where
  keyword k vs := if literal k vs then some vs else none
  transformed xs := if xs = [ascii "ca"] then some xs else none

theorem preservesScript (s : Text) (r : Option Text) (vs : Parts) :
    (primary ⟨ascii "sh",some s,r,vs⟩).script = some s := rfl

theorem preservesRegion (s : Option Text) (r : Text) (vs : Parts) :
    (primary ⟨ascii "cnr",s,some r,vs⟩).region = some r := rfl

end JsProof.Objects.Intl.TagOrder
