import ObjectIntlNumeral
import ObjectIntlPreferenceRecord
import ObjectIntlCatalogCollation

/-!
ECMA-402 §§9.2.7 and 10.2.3. Use the existing two-stage choice
operation of ResolveLocale. The empty list is the internal null default
for "co" only. A Unicode key with no type denotes the text "true" and
round-trips through CanonicalizeUValue without a type.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CollatorKeys
open Values (Text)
open Options (ascii)
open Numeral (Catalog Pick stage revise)

inductive Axis where
  | co | kf | kn
  deriving Repr, Lean.ToExpr, DecidableEq

def Axis.name : Axis → String
  | .co => "collation" | .kf => "caseFirst" | .kn => "numeric"

def Axis.tag : Axis → String
  | .co => "co" | .kf => "kf" | .kn => "kn"

def Axis.visible (f : Preference.Features) : Axis → Bool
  | .co => true | .kf => f.caseFirst | .kn => f.numeric

def Axis.valid : Axis → Text → Bool
  | .co => LocaleOptions.listed ["eor","phonebk","pinyin","search","standard","invalid"]
  | .kf => LocaleOptions.listed ["upper","lower","false"]
  | .kn => LocaleOptions.listed ["true","false"]

inductive Usage where
  | sort | search
  deriving Repr, Lean.ToExpr, DecidableEq

def Usage.label : Usage → Text
  | .sort => ascii "sort" | .search => ascii "search"

inductive Literal where
  | string (s : Text) | flag (b : Bool)
  deriving Repr, Lean.ToExpr, DecidableEq

def Literal.value : Literal → Value
  | .string s => Locales.text s
  | .flag b => Preference.flag b

def Literal.option : Literal → Text
  | .string s => s
  | .flag b => ascii (if b then "true" else "false")

def Literal.accepted (a : Axis) (v : Literal) :=
  match a,v with
  | .kn,.flag _ => true
  | .kn,.string _ | _,.flag _ => false
  | _,.string s => a.valid s

def present (a : Axis) (s : Text) : Literal :=
  match a with
  | .co => .string (if s = [] then ascii "default" else s)
  | .kf => .string s
  | .kn => .flag (decide (s = ascii "true"))

def locale (base : Text) (a : Axis) (p : Pick) :=
  if p.retained then base ++ (ascii ("-u-" ++ a.tag) ++
    if p.system = ascii "true" then [] else 45::p.system)
  else base

structure Answer where
  locale : Text
  value : Literal
  deriving Repr, Lean.ToExpr, DecidableEq

def answer (base : Text) (a : Axis) (p : Pick) : Answer :=
  ⟨locale base a p,present a p.system⟩

def pick (d : Catalog) (ext option : Option Text) := revise d (stage d ext) option

theorem same {d : Catalog} {x} (has : d.supports x = true) :
    pick d (some x) (some x) = ⟨x,true⟩ := by
  rw [pick,stage,ite_eq_left has,revise,ite_eq_right (fun h => h.1 rfl)]

theorem changed {d : Catalog} {x y} (has : d.supports x = true)
    (also : d.supports y = true) (other : y ≠ x) :
    pick d (some x) (some y) = ⟨y,false⟩ := by
  rw [pick,stage,ite_eq_left has,revise,ite_eq_left ⟨other,also⟩]

theorem unused {d : Catalog} {x} (bad : d.supports x = false) (ext) :
    pick d ext (some x) = pick d ext none := by
  rw [pick,pick,revise,revise,ite_eq_right (fun h => Bool.noConfusion (bad.symm.trans h.2))]

/-- Locale matching depends on the base with private material preserved.
The support and default lookups use the selected locale. -/
structure Data where
  best : Text → Text
  rows : Usage → Text → Axis → Catalog
  null : ∀ m l, (rows m l .co).defaultSystem = []
  standard : ∀ m l, (rows m l .co).supports (ascii "standard") = false
  search : ∀ m l, (rows m l .co).supports (ascii "search") = false

def Data.co (d : Data) (m : Usage) (base : Text) := d.rows m (d.best base) .co

def Data.sort (d : Data) : Catalogue.Table.SortData where
  matched := d.best
  offers := fun l v => (d.rows .sort l .co).supports v
  noStandard := d.standard .sort
  noSearch := d.search .sort

def Data.result (d : Data) (m : Usage) (base : Text) (a : Axis)
    (ext option : Option Text) :=
  let l := d.best base
  answer l a (pick (d.rows m l a) ext option)

theorem plain (d : Data) (m : Usage) (base) :
    d.result m base .co none none = ⟨d.best base,.string (ascii "default")⟩ := by
  change answer _ _ ⟨(d.rows m (d.best base) .co).defaultSystem,false⟩ = _
  rw [d.null];rfl

theorem catalogue (d : Data) (base x) (typed : x ≠ []) :
    (d.result .sort base .co (some x) none).value =
      .string (Catalogue.Table.resolved d.sort base x) := by
  let row := d.rows .sort (d.best base) .co
  change present .co (stage row (some x)).system =
    .string ((if row.supports x then some x else none).getD (ascii "default"))
  cases yes : row.supports x with
  | false =>
    rw [stage,yes]
    have deflt : row.defaultSystem = [] := d.null _ _
    change present .co row.defaultSystem = _
    rw [deflt];rfl
  | true =>
    rw [stage,yes]
    change present .co x = _
    rw [present,ite_eq_right typed];rfl

end JsProof.Objects.Intl.CollatorKeys
