import Test262IntlNumberSpanProbe
import ObjectIntlRelativeParts

/-!
For every relative part, the unit field contributes a probe exactly
when present. Each propertyHelper check sees the previous mutation
on the same record, including the deletion after a successful write.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlRelativeResult
open Values Objects


open Classes (Store)
open Intl.Relative (Part text)
open Intl.Options (ascii)
open IntlPluralProperties (Checked Requests Matches checked)
open IntlNumberSpan (eligible)

def fields (p : Part) : List (Text × Text) :=
  [(ascii "type",p.kind),(ascii "value",p.value)] ++
    match p.unit with
    | none => []
    | some v => [(ascii "unit",v)]

def requests (p : Part) : Requests :=
  (fields p).map fun (k,v) => (k,some (text v))

theorem matchesPart (p : Part) : Matches p.view (requests p) := by
  obtain ⟨k,v,u⟩ := p
  intro key d hit
  cases u with
  | none =>
    cases hit with
    | head => exact ⟨rfl,fun _ eq => by cases eq; exact eligible _⟩
    | tail _ later =>
      cases later with
      | head => exact ⟨rfl,fun _ eq => by cases eq; exact eligible _⟩
      | tail _ last => cases last
  | some x =>
    cases hit with
    | head => exact ⟨rfl,fun _ eq => by cases eq; exact eligible _⟩
    | tail _ later =>
      cases later with
      | head => exact ⟨rfl,fun _ eq => by cases eq; exact eligible _⟩
      | tail _ last =>
        cases last with
        | head => exact ⟨rfl,fun _ eq => by cases eq; exact eligible _⟩
        | tail _ no => cases no

theorem unique (p : Part) : ((requests p).map Prod.fst).Nodup := by
  obtain ⟨k,v,u⟩ := p
  cases u
  · change [ascii "type",ascii "value"].Nodup
    exact Intl.ResultTable.unique (by kernel_rfl)
  · change [ascii "type",ascii "value",ascii "unit"].Nodup
    exact Intl.ResultTable.unique (by kernel_rfl)

theorem probed {h : Store} {i : ObjectId} {p : Part} (node : h.node i = some p.view) :
    ∃ t, Checked i h (requests p) t :=
  checked node (unique p) (matchesPart p)

end JsProof.Test262.IntlRelativeResult
