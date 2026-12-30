import ObjectIntlTagAliasData

/-!
Finite projection of the pinned testIntl.js predicate. On these tags
there is exactly one Unicode key and no potential duplicate singleton or
variant. Compare an independently rebuilt helper spelling to the original,
without reading the service result or using it to drive the assertions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.TagAlias
open Values (Text)
open TagOrder (Parts ukey guarded)
open LanguageId (Entry parse)
open Options (ascii)

def eligible (e : Entry) :=
  decide (e.language = ascii "und" ∨ e.language = ascii "en") &&
  e.script.isNone && e.region.all (fun r => Canonical.admitted r TagOrder.regions)

def helper (s : Text) : Option Bool := do
  if malformed s then return false
  let e := parse s
  guard (eligible e)
  let [117]::k::xs := e.tail | none
  guard (ukey k && xs.all LocaleOptions.typePart)
  let normalized ← keyword .helper k xs
  return decide ({e with tail:=[117]::k::normalized}.render = s)

inductive Helper (s : Text) : Bool → Prop where
  | invalid : Invalid s → Helper s false
  | checked {k : Text} {xs output : Parts} :
      eligible (parse s) = true →
      (parse s).tail = [117]::k::xs →
      ukey k = true → xs.all LocaleOptions.typePart = true →
      keyword .helper k xs = some output →
      Helper s (decide ({parse s with tail:=[117]::k::output}.render = s))

theorem checked {s value} (ok : helper s = some value) : Helper s value := by
  rw [helper] at ok
  split at ok
  next bad => cases ok; exact .invalid (invalid bad)
  next =>
    obtain ⟨language,rest⟩ := guarded ok
    split at rest
    next k xs fields =>
      obtain ⟨verified,body⟩ := guarded rest
      obtain ⟨normalized,replace,eq⟩ := Assign.bind_some_iff.mp body
      cases eq
      rw [Bool.and_eq_true] at verified
      exact .checked language fields verified.1 verified.2 replace
    next => cases rest

def positive (s t : Text) : Bool :=
  decide (helper t = some true) && decide (applied s = some (.name t))

def alias (s t : Text) : Bool :=
  decide (helper s = some false) && positive s t

structure Matched (s t : Text) : Prop where
  reference : Helper t true
  actual : Succeeded (rules .cldr48) s t

structure Replaced (s t : Text) : Prop extends Matched s t where
  original : Helper s false
  changed : s ≠ t

theorem matched {s t} (ok : positive s t = true) : Matched s t := by
  rw [positive,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at ok
  exact ⟨checked ok.1,succeeded ok.2⟩

theorem replaced {s t} (ok : alias s t = true) : Replaced s t := by
  rw [alias,Bool.and_eq_true,decide_eq_true_eq] at ok
  refine ⟨matched ok.2,checked ok.1,?_⟩
  have x := ok.1
  have y := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp ok.2).1
  intro eq
  rw [eq,y] at x
  cases x

end JsProof.Objects.Intl.TagAlias
