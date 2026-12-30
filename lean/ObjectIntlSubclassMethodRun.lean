import ObjectIntlSubclassMethodCapture
import ObjectIntlSubclassMethodMap
import ObjectIntlSubclassMethodSort
import ObjectIntlCanonicalTag

/-!
The locale oracle is shared for a fixed locale list, default options
and one unmodified realm. It provides text on the observed arguments or
a consistent collation preorder. Neither language support nor a particular
host sort order is required. There are no user callbacks inside the service.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.SubclassMethod
open Values (Text)
open Options (ascii)
open Temporal.Target (plain)

def Obtained : Family → List Value → Prop
  | .getter s,items =>
    Captures s 10 11 2 (left s items) (direct (.getter s) items) ∧
    Captures s 14 15 3 (right s items) (derived (.getter s) items)
  | .plural,items =>
    Selected (direct .plural items) 10 2 ∧ Selected (derived .plural items) 14 3

def operations (f : Family) (items : List Value) : Prop :=
  match f with
  | .getter .collator =>
    ∀ rank, sorts plain (arrays f items) 7 11 15 rank (some 0) items
  | _ =>
    ∀ render : Value → Text, maps plain (arrays f items) 7 11 15
      (fun x => .primitive (.text (render x))) (some 0) items

structure Compared (f : Family) (items : List Value) : Prop where
  inputTags : Language.Necessary (ascii "tlh") ∧ Language.Necessary (ascii "id") ∧
    Language.Necessary (ascii "en")
  initialization : Setup f items
  extracted : Obtained f items
  agreement : operations f items

theorem compared (f : Family) (items : List Value) (bound : items.length ≤ Arrays.maxLength) :
    Compared f items := by
  refine ⟨⟨Canonical.envelope rfl,Canonical.envelope rfl,Canonical.envelope rfl⟩,
    setup f items,?_,?_⟩
  · cases f with
    | getter s => exact captures s items
    | plural => exact selected items
  · have data := (setup f items).data
    have map := fun (g : Value → Text) => mapped plain 11 15
      (fun x => .primitive (.text (g x))) data bound
    cases f with
    | getter s =>
      cases s with
      | collator => exact fun rank => sorted plain 11 15 rank data bound
      | _ => exact map
    | plural => exact map

end JsProof.Objects.Intl.SubclassMethod
