import ObjectIntlSystemDigitsAmount
import ObjectIntlBound

/-!
The English decimal pattern used by the adapter has no affix for a
nonnegative whole digit. The theorem makes both that locale-data condition
and support of the advertised numbering systems explicit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SystemDigits
open Values (Text Number)
open Locales (text)
open Digits.Access (literal peek)

def arguments (s : Text) : Digits.Access.Entries := [("numberingSystem",text s)]

theorem key {r : Entry} (mem : r ∈ table) : r.key ∈ Catalogue.digits := by
  rw [← keys]
  have insert {xs : List Entry} (hit : r ∈ xs) : r.key ∈ xs.map Entry.key := by
    induction xs with
    | nil => cases hit
    | cons head tail ih =>
      cases List.mem_cons.mp hit with
      | inl eq => exact List.mem_cons.mpr (.inl (congrArg Entry.key eq))
      | inr rest => exact List.mem_cons.mpr (.inr (ih rest))
  exact insert mem

structure Locale (xs : List Text) where
  baseTag : Text
  list : Catalogue.Published .numerals xs
  data : Catalogue.OptionsData xs
  before : Text → Text
  after : Text → Text

def Locale.Plain {xs} (locale : Locale xs) : Prop :=
  ∀ k ∈ Catalogue.digits, locale.before k = [] ∧ locale.after k = []

def resolved {xs} (locale : Locale xs) (s : Text) :=
  (Numeral.resolve locale.data.catalog ⟨locale.baseTag, none, some s⟩).system

structure Selected {xs} (locale : Locale xs) (s : Text) : Prop where
  order : ∀ call, Digits.Access.Walk call (Round.scene (arguments s)) 1
    (literal (arguments s)) (Options.names .number)
  option : peek (literal (arguments s)) "numberingSystem" = text s
  validKey : Catalogue.inType s = true
  options : Round.SettingsOf (literal (arguments s)) settings
  chosen : resolved locale s = s

theorem selected {xs} (locale : Locale xs) {r : Entry} (mem : r ∈ table) :
    Selected locale r.key := by
  have hit := locale.list.required rfl _ (key mem)
  refine ⟨Round.gets _,rfl,locale.list.valid _ hit,Round.configured rfl,?_⟩
  rw [resolved,Numeral.option_iff,locale.data.matchesList]
  exact Catalogue.supported_iff.mpr hit

/-- One format operation with the numbering system and bound receiver
identified before the locale data are applied. -/
def invoke {xs} (locale : Locale xs) (r : Entry) (h : Bound.State) (id f : ObjectId)
    (x : Number) : Option Text :=
  let k := resolved locale r.key
  if h.extra.captures f = some (.number,id) ∧ k = r.key then
    match showDigit r.alphabet x with
    | some actual => some (locale.before k ++ actual ++ locale.after k)
    | none => none
  else none

theorem invoked {xs} {locale : Locale xs} (plain : locale.Plain) {r : Entry} (mem : r ∈ table)
    {h : Bound.State} {id f : ObjectId} (got : h.extra.captures f = some (.number,id))
    (i : Nat) (inside : i ∈ indices) :
    invoke locale r h id f (.ofNat i) = some (digit r.alphabet i) := by
  have choose := (selected locale mem).chosen
  have lead := plain _ (key mem)
  rw [invoke,ite_eq_left ⟨got,choose⟩,(step _ i inside).actual]
  simp only [choose,lead.1,lead.2,List.nil_append,List.append_nil]

end JsProof.Objects.Intl.SystemDigits
