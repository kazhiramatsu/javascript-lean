import ObjectIntlCatalog

/-!
When every advertised time zone is a primary identifier, the
case-insensitive name lookup returns that spelling. Non-primary
aliases may occur anywhere in the inventory. Their records must
respect uniqueness of folded names.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Catalogue
open Values (Text)

structure Zone where
  name : Text
  primary : Text
  deriving Repr

def Zone.fold (z : Zone) := z.name.map Language.lower

def lookup (x : Text) : List Zone → Option Text
  | [] => none
  | z::zs => if x.map Language.lower = z.fold then some z.primary else lookup x zs

structure Zones (xs : List Text) where
  records : List Zone
  unique : ∀ a ∈ records, ∀ b ∈ records, a.fold = b.fold → a = b
  published : ∀ x ∈ xs, (⟨x,x⟩ : Zone) ∈ records

theorem primary (zs : Zones xs) {x : Text} (ok : x ∈ xs) :
    lookup x zs.records = some x := by
  have hit := zs.published x ok
  have narrow : ∀ z ∈ zs.records, x.map Language.lower = z.fold → z.primary = x := by
    intro z mem same
    exact congrArg Zone.primary (zs.unique _ hit _ mem same).symm
  generalize zs.records = records at hit narrow ⊢
  induction records with
  | nil => cases hit
  | cons z zs ih =>
    rw [lookup]
    split
    · next eq => exact congrArg some (narrow z (.head _) eq)
    · next ne =>
      cases hit with
      | head => exact False.elim (ne rfl)
      | tail _ ok => exact ih ok (fun y mem => narrow _ (.tail _ mem))

end JsProof.Objects.Intl.Catalogue
