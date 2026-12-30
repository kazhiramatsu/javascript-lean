import Test262IntlResolvedSingle
import ObjectIntlRows
import Test262IntlResolvedRead

/-!
One constructor per callback, or independent constructor calls.
All property probes on one returned object use the same mutable heap.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlResolved
open Values Objects

open GeneratorMeta (V Store key str flag num unpack repack guarded)
open Intl.Options (Each every each)

def row (c : Case) (values : Option (List V)) (kind : V) :=
  match values with
  | none => single c kind .undef
  | some xs => every xs (single c kind)

def Row (c : Case) (values : Option (List V)) (kind : V) :=
  match values with
  | none => Success c kind .undef
  | some xs => Each xs (single c kind) (Success c kind)

theorem checkedRow (c : Case) (values : Option (List V)) {kind} (ok : row c values kind = true) :
    Row c values kind := by
  cases values with
  | none => exact checked ok
  | some xs => exact each ok (fun _ accepted => checked accepted)

def verify : Program → Bool
  | .order items => !items.isEmpty && items.all (fun c => single c .undef .undef)
  | .grouped kinds values c => every kinds (row c values)

def Passed : Program → Prop
  | .order items => items.isEmpty = false ∧ ∀ c ∈ items, Success c .undef .undef
  | .grouped kinds values c => Each kinds (row c values) (Row c values)

theorem verified {p : Program} (ok : verify p = true) : Passed p := by
  cases p with
  | order items =>
    rw [verify,Bool.and_eq_true,Bool.not_eq_true',Values.checked_all] at ok
    exact ⟨ok.1,fun c mem => checked (ok.2 c mem)⟩
  | grouped kinds values c => exact each ok (fun _ h => checkedRow c values h)

end JsProof.Test262.IntlResolved
