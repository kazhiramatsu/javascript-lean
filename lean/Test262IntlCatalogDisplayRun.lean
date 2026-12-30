import Test262IntlCatalogDisplayRead
import ObjectIntlCatalogRoster
import ObjectIntlCatalogGrid

/-!
Each path consumes concrete keys and arrays from the source.
The theorem is quantified over the exposed data interface, including
the supplied English names or sampled collation sort options.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlCatalogDisplay
open Values Objects


open Intl.Catalogue
open Intl.Catalogue.Table

def Program.group : Program → Group
  | .calendar => .calendars
  | .currency => .currencies
  | .collation => .collations
  | .zone => .zones

def verify (profile p : Program) := decide (profile = p)

/-- A display name outside the list violates the second currency loop.
No completeness assumption is needed for this direction. -/
theorem missingName {xs : List Text} {f : Fields} {name : Text} {i j k : Nat}
    (shape : currency [i,j,k] = true)
    (present : f [i,j,k] = some name) (absent : [i,j,k] ∉ xs) :
    ¬ Probe xs f i j k ∧ ¬ ∃ d : English xs .currencyCode, d.fields = f := by
  constructor
  · rintro ⟨_,ok⟩
    unfold Checked identify at ok
    rw [unchanged (s:=.currencyCode) shape,Option.map_some,present] at ok
    exact absent (supported_iff.mp (ok rfl))
  · rintro ⟨d,h⟩
    exact absent (d.complete rfl _ shape name (h.symm ▸ present))

theorem exhausted {d : SortData} {x : Text} {ls : List Text}
    (miss : ∀ l ∈ ls, resolved d l x ≠ x) :
    Tried d x ls false ls ∧ ¬ Offers d ls x := by
  constructor
  · induction ls with
    | nil => exact .endOf
    | cons l rest ih =>
      exact .advance (readCo d l x) (miss l (List.Mem.head _))
        (ih fun y h => miss y (List.Mem.tail _ h))
  · rintro ⟨l,h,hit⟩
    apply miss l h
    rw [resolved,co,ite_eq_left hit]
    rfl

/-- Failure in the advertised loop precedes the helper's reverse check. -/
theorem missingSort {d : SortData} {x : Text} {xs : List Text}
    (hit : x ∈ xs) (miss : ∀ l ∈ locales, resolved d l x ≠ x) :
    Tried d x locales false locales ∧
    ∀ helper, ¬ ∃ r : Roster xs helper, r.sortData = d := by
  obtain ⟨run,no⟩ := exhausted miss
  refine ⟨run,?_⟩
  rintro helper ⟨r,h⟩
  exact no (h ▸ r.covered x hit)

def CurrencyResult (xs : List Text) :=
  (∀ d, CurrencyChecks xs d) ∧
  ∀ (f : Fields) name, f [65,68,80] = some name → [65,68,80] ∉ xs →
    ¬ Probe xs f 65 68 80 ∧ ¬ ∃ d : English xs .currencyCode, d.fields = f

def CollationResult (xs : List Text) :=
  (∀ helper d, CollationChecks xs helper d) ∧
  ∀ (d : SortData), let x := Intl.Options.ascii "pinyin"
    x ∈ xs → (∀ l ∈ locales, resolved d l x ≠ x) →
      Tried d x locales false locales ∧
      ∀ helper, ¬ ∃ r : Roster xs helper, r.sortData = d

def Queries (xs : List Text) : Program → Prop
  | .calendar => ∀ d, CalendarChecks xs d
  | .currency => CurrencyResult xs
  | .collation => CollationResult xs
  | .zone => (TimeZones xs → Visits xs required) ∧
      (zone false 1 ∉ xs → supported (zone false 1) xs = false ∧
        ¬ Visits xs required ∧ ¬ Nonempty (TimeZones xs))

def Passed (profile p : Program) :=
  profile = p ∧ ∀ xs, Published p.group xs →
    (∀ parent h, Intl.Canonical.Created (S:=Unit) parent h xs) ∧ Queries xs p

theorem verified {profile p} (ok : verify profile p = true) : Passed profile p := by
  refine ⟨of_decide_eq_true ok,?_⟩
  intro xs pub
  refine ⟨fun parent h => Intl.Canonical.created parent h pub.lengths,?_⟩
  cases p with
  | calendar => exact calendars pub
  | currency => exact ⟨currencies pub,fun _ _ => missingName (by decide)⟩
  | collation => exact ⟨fun _ => collations pub,fun _ hit miss => missingSort hit miss⟩
  | zone => exact ⟨fixed,unsupported⟩

end JsProof.Test262.IntlCatalogDisplay
