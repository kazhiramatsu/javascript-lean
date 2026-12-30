import ObjectIntlInfoRecords
import Test262IntlProbeRecordChange

/-!
LocaleDirection may be unavailable even after likely
subtag maximization. The direction key is always present. A
known direction is required for the "ltr" or "rtl" assertion.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlProbeRecord
open Values Objects


open Intl.Info
open Intl.Options (ascii field)
open Intl.Locales (text)
def direction (b : Bool) : Text := ascii (if b then "rtl" else "ltr")

structure DirectionChecked (h : Classes.Store) (p : ObjectId) (b : Bool) : Prop where
  ready : TextResult h p (some b)
  keys : (textObject p (some b)).ownKeys = [field "direction"]
  changed : ∃ t, IntlResolved.Tested h.nodes.length
    (h.allocate (textObject p (some b))).2 [(ascii "direction",text (direction b))] t
  either : direction b = ascii "rtl" ∨ direction b = ascii "ltr"

theorem directionChecked (h : Classes.Store) (p : ObjectId) (b : Bool) :
    DirectionChecked h p b := by
  have created := text_result h p (some b)
  refine ⟨created,rfl,?_,?_⟩
  · have probe : ProbeOK (text (direction b)) DataProbe.trial := by
      cases b <;> exact ⟨rfl,by decide⟩
    have own : (textObject p (some b)).own (.string (ascii "direction")) =
        some (.fresh (text (direction b))) := created.field
    obtain ⟨t,ran,_⟩ := single created.node own probe
    exact ⟨t,ran⟩
  · cases b
    · exact .inr rfl
    · exact .inl rfl

theorem unknown_direction (p : ObjectId) :
    (textObject p none).ownKeys = [field "direction"] ∧
    (textObject p none).own (field "direction") = some (.fresh .undef) :=
  ⟨rfl, (text_result (⟨[],()⟩ : Heap Unit) p none).field⟩

end JsProof.Test262.IntlProbeRecord
