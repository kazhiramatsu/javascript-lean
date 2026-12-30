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

def Queries (xs : List Text) : Program → Prop
  | .calendar => ∀ d, CalendarChecks xs d
  | .currency => ∀ d, CurrencyChecks xs d
  | .collation => ∀ helper d, CollationChecks xs helper d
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
  | currency => exact currencies pub
  | collation => exact fun _ => collations pub
  | zone => exact ⟨fixed,unsupported⟩

end JsProof.Test262.IntlCatalogDisplay
