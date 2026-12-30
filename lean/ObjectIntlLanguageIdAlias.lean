import ObjectIntlLanguageIdParts

/-!
Unicode TR35 Annex C and CLDR 48 supplementalMetadata and likelySubtags.
Only two likely-subtag requests are admitted for the split territory SU.
An unknown data request cannot prove success or a RangeError.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LanguageId
open Values (Text)
open Options (ascii)
open Canonical (admitted)

def simpleLanguage := ["de","en","fr","it","ru","sv","und","zh"].map ascii
def simpleScript := ["armn","bali","brai","cyrl","latn","null"].map ascii
def simpleRegion := ["am","de","dk","fr","gb","nz","ru","us"].map ascii
def successors := ["ru","am","az","by","ee","ge","kz","kg","lv","lt","md","tj","tm","ua","uz"].map ascii

def likely (e : Entry) : Option Text :=
  if e.script = some (ascii "armn") then
    if e.language = ascii "und" then some (ascii "am")
    else if e.language = ascii "ru" then some (ascii "ru")
    else none
  else none

def region (e : Entry) (r : Text) : Option Text := do
  if r = ascii "554" then return ascii "nz"
  if r = ascii "su" then
    let suggestion ← likely e
    return if admitted suggestion successors then suggestion else ascii "ru"
  guard (admitted r simpleRegion)
  return r

def stable (e : Entry) :=
  admitted e.language simpleLanguage &&
    opt (fun s => admitted s simpleScript) e.script

def normalize (e : Entry) : Option Entry := do
  guard (e.valid && stable e)
  let r ← match e.region with
    | none => some none
    | some r => (region e r).map some
  return {e with region:=r}

structure Normal (e t : Entry) : Prop where
  grammar : Grammar e
  applicable : stable e = true
  primary : t.language = e.language
  script : t.script = e.script
  suffix : t.tail = e.tail
  result : match e.region with
    | none => t.region = none
    | some r => ∃ s, region e r = some s ∧ t.region = some s

theorem normalized {e t} (ok : normalize e = some t) : Normal e t := by
  rw [normalize] at ok
  by_cases good : (e.valid && stable e) = true
  · rw [show guard ((e.valid && stable e) = true) = some () from ite_eq_left good] at ok
    obtain ⟨gram,table⟩ := Bool.and_eq_true_iff.mp good
    dsimp only [Bind.bind,Option.bind] at ok
    cases old : e.region with
    | none =>
      rw [old] at ok
      cases ok
      refine ⟨grammar gram,table,rfl,rfl,rfl,?_⟩
      rw [old]
    | some r =>
      rw [old] at ok
      dsimp only at ok
      cases result : region e r with
      | none => rw [result] at ok;cases ok
      | some s =>
        rw [result] at ok; cases ok
        refine ⟨grammar gram,table,rfl,rfl,rfl,?_⟩
        rw [old]; exact ⟨s,result,rfl⟩
  · rw [show guard ((e.valid && stable e) = true) = (none : Option Unit) from
      ite_eq_right good] at ok
    cases ok

def stages (e : Entry) (k : Key) (value : Option Text) :=
  (normalize e).bind fun old => normalize (put old k value)

theorem preservesExtension {e k v t} (ready : stages e k v = some t) : t.tail = e.tail := by
  obtain ⟨old,first,second⟩ := Assign.bind_some_iff.mp ready
  exact (normalized second).suffix.trans ((tail_unchanged _ _ _).trans (normalized first).suffix)

def early := parse (ascii "und-Armn-SU")
def russian := some (ascii "ru")
theorem formerTerritory :
    (stages early .language russian).map Entry.render = some (ascii "ru-Armn-AM") ∧
    (normalize (put early .language russian)).map Entry.render = some (ascii "ru-Armn-RU") :=
  ⟨rfl,rfl⟩

theorem wrongOrder :
    stages early .language russian ≠ normalize (put early .language russian) := by
  intro bad
  have wrong := formerTerritory.1
  rw [bad,formerTerritory.2] at wrong
  cases wrong

end JsProof.Objects.Intl.LanguageId
