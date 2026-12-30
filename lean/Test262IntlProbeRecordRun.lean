import Test262IntlProbeRecordRead
import Test262IntlProbeRecordDisplay
import Test262IntlProbeRecordPlural
import Test262IntlProbeRecordDirection
import Test262IntlProbeRecordWeek
import Test262IntlLanguageTagsSite

/-!
Every successful control carries the projected operations
and all its destructive helper probes. The data profile exposes only
the missing-direction and chosen-locale assumptions.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlProbeRecord
open Values Objects


open Intl.Info (Data Table27 Constructed)
open Intl.Options (ascii field)
open IntlLanguageTags (Entered)

def names (xs : List Text) := xs.map Key.string

def verify (data : Bool) : Program → Bool
  | .week ks => !data && decide (names ks = [field "firstDay",field "weekend"])
  | .direction ks => data && decide (names ks = [field "direction"])
  | .display ks locale extra => data && decide (names ks = propertyNames) &&
      decide (names extra = propertyNames) && decide (locale = ascii "en-US")
  | .plural allowed => !data && valid allowed

def Passed (data : Bool) : Program → Prop
  | .week ks => data = false ∧ Entered .locale ∧
      (∀ p h, Constructed .en p (h : Classes.Store)) ∧
      ∀ (d : Data), Table27 (d.week .en) → ∀ h p a,
        WeekChecked h p a (d.week .en) ∧ ∀ i, (Intl.Info.weekObject p i (d.week .en)).ownKeys = names ks
  | .direction ks => data = true ∧ Entered .locale ∧
      (∀ p h, Constructed .en p (h : Classes.Store)) ∧
      ∀ (d : Data) b, d.rtl .en = some b → ∀ h p,
        DirectionChecked h p b ∧ (Intl.Info.textObject p (some b)).ownKeys = names ks
  | .display ks locale extra => data = true ∧ locale = ascii "en-US" ∧
      names ks = propertyNames ∧ names extra = propertyNames ∧
      ∀ actual, actual = locale → DisplayChecked actual
  | .plural allowed => data = false ∧ Entered .plural ∧ ∀ h p a s, PluralChecked h p a s allowed

theorem verified {helpers : Bool} {p} (ok : verify helpers p = true) : Passed helpers p := by
  cases p with
  | week ks =>
    rw [verify,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at ok
    refine ⟨ok.1,IntlLanguageTags.locale,fun _ _ => Intl.Info.constructed ..,?_⟩
    intro d table h p a
    have good := weekChecked h p a table
    exact ⟨good,fun i => (good.keys i).trans ok.2.symm⟩
  | direction ks =>
    rw [verify,Bool.and_eq_true,decide_eq_true_eq] at ok
    refine ⟨ok.1,IntlLanguageTags.locale,fun _ _ => Intl.Info.constructed ..,?_⟩
    intro d b _ h p
    have good := directionChecked h p b
    exact ⟨good,good.keys.trans ok.2.symm⟩
  | display ks locale extra =>
    rw [verify,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      decide_eq_true_eq,decide_eq_true_eq] at ok
    exact ⟨ok.1.1.1,ok.2,ok.1.1.2,ok.1.2,fun actual selected => displayChecked actual (selected.trans ok.2)⟩
  | plural allowed =>
    rw [verify,Bool.and_eq_true,Bool.not_eq_true'] at ok
    exact ⟨ok.1,IntlLanguageTags.member .plural (.tail _ (.tail _ (.tail _ (.head _)))),fun h p a s => pluralChecked h p a s ok.2⟩

end JsProof.Test262.IntlProbeRecord
