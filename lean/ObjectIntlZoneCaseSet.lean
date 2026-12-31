import ObjectIntlNamedZoneLoop
import ObjectIntlCatalogSet
import ObjectKeyedVisit

/-!
The generated array is spread into a Set and then read out using its
default iterator. Stable string deduplication is derived from ordinary
Set insertion, including repeated keys. No numeric normalization,
holes, callback writes or deletions are involved.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ZoneCase
open Values (Text)
open Locales (text)
open Options (ascii)
open Catalogue (Zone Zones)
open NamedZone (Edition select fold uppercase)

open Canonical (add admitted)

def entry (s : Text) : Keyed.Entry := ⟨text s,text s⟩
def table (xs : List Text) := xs.map (fun x => some (entry x))

theorem write (x xs) :
    Keyed.write (text x) (text x) (table xs) = table (add xs x) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    by_cases yes : y = x
    · subst y
      have hit : admitted x (x::ys) = true := Canonical.admits_iff.mpr (.head _)
      rw [add,ite_eq_left hit]
      change Keyed.write (text x) (text x) (some (entry x)::table ys) = _
      rw [Keyed.write,ite_eq_left (show (entry x).key = text x from rfl)];rfl
    · have no : (entry y).key ≠ text x := by
        intro eq
        change text y = text x at eq
        cases eq
        exact yes rfl
      have tail : admitted x (y::ys) = admitted x ys := by
        change (decide (x=y) || admitted x ys) = _
        rw [decide_eq_false (Ne.symm yes)];rfl
      have more : add (y::ys) x = y :: add ys x := by
        rw [add,add,tail];split <;> rfl
      rw [more]
      change Keyed.write (text x) (text x) (some (entry y)::table ys) = _
      rw [Keyed.write,ite_eq_right no,ih];rfl

def store : List Text → List Text → List Text
  | seen,[] => seen
  | seen,x::xs => store (add seen x) xs

theorem adds (reg id seen xs) :
    Catalogue.Adds reg id (table seen) xs (table (store seen xs)) := by
  induction xs generalizing seen with
  | nil => exact .done
  | cons x xs ih =>
    refine .step (t':=table (add seen x)) ?_ (ih _)
    rw [← write]
    exact .stored (j:=text x) rfl

theorem order (xs : List Text) : Keyed.Visits (table xs) (.openAt 0) (xs.map entry) := by
  suffices eq : Keyed.elements (table xs) = xs.map entry by
    rw [← eq];exact Keyed.visits_all _
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change entry x :: Keyed.elements (table xs) = _
    rw [ih];rfl

end JsProof.Objects.Intl.ZoneCase
