import ObjectIntlCatalogZones
import ObjectIntlDateMirrorGate
import ObjectIntlCanonicalBox
import Test262Reflexivity

/-!
ECMA-402 §6.5.2 and CreateDateTimeFormat. The version of the latter
in ECMA-402 2026 uses [[PrimaryIdentifier]]. The canonical-tz change
and Temporal §15.4.1 preserve [[Identifier]]. Keeping the lookup shared
isolates that precise change. Numeric offsets are a separate branch.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.NamedZone
open Values (Text)
open Options (ascii)
open Catalogue (Zone Zones)
open Temporal.ISO (zoneName zoneOffset)

inductive Edition where
  | primary | identifier
  deriving Repr, Lean.ToExpr, DecidableEq

def read (e : Edition) (z : Zone) : Text :=
  match e with
  | .primary => z.primary
  | .identifier => z.name

def fold (s : Text) := s.map Language.lower

def locate (s : Text) : List Zone → Option Zone
  | [] => none
  | z::zs => if fold s = z.fold then some z else locate s zs

def select (e : Edition) (s : Text) (zs : List Zone) : Option Text :=
  (locate s zs).map (read e)

theorem primary (s zs) :
    select .primary s zs = Catalogue.lookup s zs := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [select,locate,Catalogue.lookup]
    change (if fold s = z.fold then some z else locate s zs).map _ =
      (if fold s = z.fold then some z.primary else Catalogue.lookup s zs)
    split
    · rfl
    · exact ih

theorem same {s t : Text} (eq : fold s = fold t) (zs) :
    locate s zs = locate t zs := by
  induction zs with
  | nil => rfl
  | cons z zs ih => rw [locate,locate,eq,ih]

variable {xs s} {cat : Zones xs} {z : Zone}

theorem present (hit : z ∈ cat.records) (spelling : fold s = z.fold) :
    locate s cat.records = some z := by
  have only : ∀ x ∈ cat.records, fold s = x.fold → z = x :=
    fun x mem eq => cat.unique _ hit _ mem (spelling.symm.trans eq)
  generalize cat.records = zs at hit only ⊢
  induction zs with
  | nil => cases hit
  | cons w ws ih =>
    rw [locate]
    split
    · next eq => exact congrArg some (only w (.head _) eq).symm
    · next neq =>
      cases hit with
      | head => exact False.elim (neq spelling)
      | tail _ ok => exact ih ok (fun y mem => only _ (.tail _ mem))

def Excluded (zs : List Zone) (s : Text) := ∀ z ∈ zs, fold s ≠ z.fold

theorem missing {zs} (bad : Excluded zs s) : locate s zs = none := by
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    rw [locate,ite_eq_right (bad z (.head _))]
    exact ih (fun x mem => bad _ (.tail _ mem))

theorem found (hit : z ∈ cat.records) (spelling : fold s = z.fold) (e) :
    select e s cat.records = some (read e z) := by
  rw [select,present hit spelling];rfl

theorem different (hit : z ∈ cat.records) (spelling : fold s = z.fold) :
    select .identifier s cat.records ≠ select .primary s cat.records ↔ z.name ≠ z.primary := by
  rw [found hit spelling,found hit spelling]
  exact ⟨fun h eq => h (congrArg some eq),fun h eq => h (Option.some.inj eq)⟩

def registry (zs : List Zone) : DateMirror.Registry where
  has s := zoneName s = true ∧ (locate s zs).isSome = true
  names _ h := h.1

end JsProof.Objects.Intl.NamedZone
