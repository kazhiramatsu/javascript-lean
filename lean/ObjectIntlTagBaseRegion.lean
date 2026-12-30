import ObjectIntlTagAliasInvoke
import ObjectIntlLanguageIdAlias

/-!
UTS #35 Annex C, CLDR 48 supplementalMetadata and likelySubtags. Keep the
country derived from the likely language and script only when it is among
the successors. Otherwise take the first successor in data order.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TagBase
open Values (Text)
open Options (ascii)
open LanguageId (Entry parse successors)
open TagOrder (guarded)
open Canonical (admitted)

def unconstrained (e : Entry) := e.script.isNone

def likely (e : Entry) : Option Text := do
  let l := e.language
  if l = ascii "und" ∧ e.script = some (ascii "armn") then return ascii "am"
  if l = ascii "sr" ∧ e.script.all (fun s => admitted s [ascii "latn",ascii "cyrl"]) = true then
    return ascii "rs"
  if l = ascii "und" ∧ e.script = some (ascii "latn") then return ascii "us"
  guard (unconstrained e)
  if l = ascii "hy" then return ascii "am"
  if l = ascii "ru" then return ascii "ru"
  if l = ascii "az" then return ascii "az"
  if l = ascii "en" ∨ l = ascii "und" then return ascii "us"
  none

def options (r : Text) :=
  if r = ascii "su" ∨ r = ascii "810" then successors
  else if r = ascii "cs" then [ascii "rs",ascii "me"]
  else if r = ascii "nt" then [ascii "sa",ascii "iq"]
  else if admitted r [ascii "ru",ascii "am",ascii "rs",ascii "sa"] then [r]
  else []

def choose (hint : Text) : List Text → Option Text
  | [] => none
  | first::others =>
    some (if admitted hint (first::others) then hint else first)

theorem chosen {hint xs actual} (ok : choose hint xs = some actual) :
    actual ∈ xs ∧ (hint ∈ xs → actual = hint) ∧
    (hint ∉ xs → xs.head? = some actual) := by
  cases xs with
  | nil => cases ok
  | cons x xs =>
    rw [choose] at ok
    split at ok
    next yes =>
      cases ok
      exact ⟨Canonical.admits yes,fun _ => rfl,fun no => False.elim (no (Canonical.admits yes))⟩
    next no =>
      cases ok
      exact ⟨.head _,fun yes => False.elim (no (Canonical.admits_iff.mpr yes)),fun _ => rfl⟩

def splitRegion (s : Text) : Option Text := do
  let e := parse s
  guard (Strings.allowed s && e.valid && e.tail.isEmpty)
  let r ← e.region
  let hint ← likely e
  let next ← choose hint (options r)
  return {e with region:=some next}.render

structure Split (s response : Text) : Prop where
  valid : Strings.allowed s = true
  grammar : LanguageId.Grammar (parse s)
  rest : (parse s).tail = []
  selection :
    ∃ r hint chosen, (parse s).region = some r ∧ likely (parse s) = some hint ∧
      chosen ∈ options r ∧ (hint ∈ options r → chosen = hint) ∧
      (hint ∉ options r → (options r).head? = some chosen) ∧
      response = {parse s with region:=some chosen}.render

theorem region {s response} (ok : splitRegion s = some response) : Split s response := by
  obtain ⟨start,rest⟩ := guarded ok
  rw [Bool.and_eq_true,Bool.and_eq_true,List.isEmpty_iff] at start
  obtain ⟨r,atRegion,body⟩ := Assign.bind_some_iff.mp rest
  obtain ⟨hint,found,after⟩ := Assign.bind_some_iff.mp body
  obtain ⟨country,picked,eq⟩ := Assign.bind_some_iff.mp after
  cases eq
  have facts := chosen picked
  exact ⟨start.1.1,LanguageId.grammar start.1.2,start.2,_,_,_,atRegion,found,
    facts.1,facts.2.1,facts.2.2,rfl⟩

def normalized (s : Text) :=
  TagOrder.canonical TagOrder.rules s <|> splitRegion s

inductive Normal (s t : Text) : Prop where
  | ordinary : TagOrder.Canonical TagOrder.rules s t → Normal s t
  | split : TagOrder.canonical TagOrder.rules s = none → Split s t → Normal s t

theorem normal {s t} (ok : normalized s = some t) : Normal s t := by
  cases first : TagOrder.canonical TagOrder.rules s with
  | none => rw [normalized,first] at ok; exact .split first (region ok)
  | some value =>
    rw [normalized,first] at ok; cases ok
    exact .ordinary (TagOrder.canonicalized first)

theorem Normal.valid {s t} (h : Normal s t) : Strings.allowed s = true := by
  cases h with
  | ordinary good => exact good.string
  | split _ good => exact good.valid

end JsProof.Objects.Intl.TagBase
