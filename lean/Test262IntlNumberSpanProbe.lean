import ObjectIntlResultTable
import Test262IntlPluralPropertiesProbe
import ObjectIntlNumberSpanArrays
import Test262Reflexivity

/-!
Preserve the destructive propertyHelper.js behavior. Every record
undergoes three independent trial writes, restorations and deletes.
The next iteration is allowed to see those mutations.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlNumberSpan
open Values Objects


open Classes (Store)
open Intl.NumberSpan (Item entry textValue)
open Intl.ListParts (Seen)
open Intl.Options (field ascii)
open IntlPluralProperties (Matches Checked Requests checked)

def requests (p : Item) : Requests :=
  [(ascii "type",some (textValue p.kind)),(ascii "value",some (textValue p.value)),
    (ascii "source",some (textValue p.origin.name))]

theorem eligible (s : Text) : ∃ dummy, IntlProbeRecord.ProbeOK (textValue s) dummy := by
  by_cases eq : textValue s = GeneratorMeta.str "unlikelyValue"
  · rw [eq]
    exact ⟨GeneratorMeta.str "unlikelyValue2",rfl,by decide⟩
  · refine ⟨GeneratorMeta.str "unlikelyValue",?_,eq⟩
    change (if textValue s = GeneratorMeta.str "unlikelyValue" then
      some (GeneratorMeta.str "unlikelyValue2") else some (GeneratorMeta.str "unlikelyValue")) = _
    exact ite_eq_right eq

theorem shape (p : Item) : Matches (entry p) (requests p) := by
  intro k v hit
  cases hit with
  | head => exact ⟨rfl,fun _ eq => by cases eq; exact eligible _⟩
  | tail _ rem =>
    cases rem with
    | head => exact ⟨rfl,fun _ eq => by cases eq; exact eligible _⟩
    | tail _ rem =>
      cases rem with
      | head => exact ⟨rfl,fun _ eq => by cases eq; exact eligible _⟩
      | tail _ no => cases no

theorem unique (p : Item) : ((requests p).map Prod.fst).Nodup := by
  change [ascii "type",ascii "value",ascii "source"].Nodup
  exact Intl.ResultTable.unique (by kernel_rfl)

structure Described (h : Store) (i : ObjectId) (p : Item) : Prop where
  node : h.node i = some (entry p)
  parent : (entry p).prototype = some 0
  readType : Seen h i (field "type") (textValue p.kind)
  readValue : Seen h i (field "value") (textValue p.value)
  readSource : Seen h i (field "source") (textValue p.origin.name)

theorem describe {h i p} (live : Heap.node h i = some (entry p)) :
    Described h i p :=
  ⟨live,rfl,fun _ => ⟨_,.own live rfl,.data⟩,fun _ => ⟨_,.own live rfl,.data⟩,
    fun _ => ⟨_,.own live rfl,.data⟩⟩

theorem probed {h i p} (live : Described h i p) : ∃ t, Checked i h (requests p) t :=
  checked live.node (unique p) (shape p)

end JsProof.Test262.IntlNumberSpan
