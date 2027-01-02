import FlowClassRegExpFlagAccess
import Test262RegexpFlagWrite

/-! Pattern and flags are independent guards. A simple atom is never a
    backslash, so the escaped and single-unit alternatives are disjoint. -/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.RegexpFlagWrite.WriteFlow
open Objects
open Values (Datum Text)
open Flow.Linear (machine effect sequence isolate isolate_eq Cell insist expectTrue Confirms)
open StringFlags (Scope Realm Literal prototype origin create reading)
open StringFlags.FlagFlow (handler handles)
open StringScripts (World)
open StringScripts.StringFlow (V)
open RegExpFlags (Flag)
open RegexpFlagProperty (Site)
open RegexpFlagAccess (Standard)
open RegexpFlagAccess.AccessFlow (valueAt valueAt_effect)
open RegExpContext.ContextFlow (Plan heapCell allocate allocate_effect)

theorem checked {xs} (ok : RegexpTerm.Disjunction xs) : RegexpTerm.valid xs = true := by
  induction ok with
  | basic valid => exact valid
  | escaped valid => exact valid
  | @left x tail valid _ ih =>
    by_cases slash : x = 92
    · subst x
      cases valid
    rw [RegexpTerm.valid.eq_4 x tail (fun eq _ => slash eq) (fun _ eq _ => slash eq)]
    exact (Bool.and_eq_true ..).mpr ⟨valid,ih⟩
  | escapedLeft valid _ ih =>
    rw [RegexpTerm.valid]
    exact (Bool.and_eq_true ..).mpr ⟨valid,ih⟩

theorem legal_iff {rx : RegexpTerm.Pattern} :
    rx.valid = true ↔ RegexpTerm.Disjunction rx.body ∧ RegexpFlagAccess.Admissible rx.flags := by
  refine ⟨RegexpTerm.sound,?_⟩
  rintro ⟨ok,yes,no⟩
  rw [RegexpTerm.Pattern.valid,Bool.and_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    RegexpFlagAccess.unique_iff]
  exact ⟨⟨checked ok,yes⟩,no⟩

end JsProof.Test262.RegexpFlagWrite.WriteFlow
