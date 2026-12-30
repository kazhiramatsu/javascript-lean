import ObjectIntlPluralCategories
import Test262IntlProbeRecordChange
import ObjectIntlTrials

/-!
Use two calls on the same receiver. Keep the first record
alive through the second allocation. The destructive probe targets
only the first record's own property.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlProbeRecord
open Values Objects


open Intl.Plural
open Intl.Options (ascii)
open Intl.Options.Trials (Input materialized)

def twiceDone (s : Supported) (p a : ObjectId) (h : Classes.Store) := finish s p a (finish s p a h)
def possible (allowed : List Text) (c : Category) := allowed.any fun t => decide (c.text = t)
def valid (allowed : List Text) := all.all (possible allowed)

private theorem contains {xs c} (ok : possible xs c = true) : c.text ∈ xs := by
  induction xs with
  | nil => cases ok
  | cons x xs ih =>
    change (decide (c.text = x) || possible xs c) = true at ok
    rw [Bool.or_eq_true,decide_eq_true_eq] at ok
    rcases ok with rfl|ok
    · exact .head _
    · exact .tail _ (ih ok)

structure PluralChecked (h : Classes.Store) (p a : ObjectId) (s : Supported)
    (allowed : List Text) : Prop where
  one : Produced s p a h
  two : Produced s p a (finish s p a h)
  different : atArray h p ≠ atArray (finish s p a h) p
  left : (twiceDone s p a h).node (atArray h p) = some (Intl.Canonical.output a s.labels)
  right : (twiceDone s p a h).node (atArray (finish s p a h) p) = some (Intl.Canonical.output a s.labels)
  iteration : ∀ sym, Input sym (s.labels.map Intl.Locales.text)
  found : ∀ c ∈ s.selected, c.text ∈ allowed
  populated : s.selected ≠ []
  checked : ∃ t, IntlResolved.Tested h.nodes.length (twiceDone s p a h)
    [(ascii "pluralCategories",.object (atArray h p))] t

theorem pluralChecked (h : Classes.Store) (p a : ObjectId) (s : Supported)
    {allowed} (ok : valid allowed = true) : PluralChecked h p a s allowed := by
  have first := produced h p a s
  have second := produced (finish s p a h) p a s
  refine ⟨first,second,distinct h s p a,second.keep _ _ first.payload,second.payload,
    fun sym => materialized _ _ ?_,?_,s.nonempty,?_⟩
  · rw [List.length_map]; exact s.bound
  · rw [valid,Values.checked_all] at ok
    exact fun c _ => contains (ok c (membership c))
  · have own : (result p (atArray h p)).own (.string (ascii "pluralCategories")) =
        some (.fresh (.object (atArray h p))) := Object.own_put _ _ _
    obtain ⟨t,ran,_⟩ := single (second.keep _ _ first.own) own (sentinel _)
    exact ⟨t,ran⟩

end JsProof.Test262.IntlProbeRecord
