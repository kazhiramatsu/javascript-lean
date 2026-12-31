import ObjectIntlLunarFieldsAnchor
import ObjectTemporalCivilMetric
import ObjectTemporalCivilDate

/-!
The anchor facts are consequences of the shared civil year provider.
Locate the containing lunar year, then its ordinal month, then its
month code. In leap years a numbered month may differ from its ordinal.
In particular all probes refer to ordinary months, not leap months.
The 1899 provider is derived from Qing.compute, later rows use ICU4X.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarFields
open DatePrimitive (millis)

def Calendar.lunar : Calendar → Temporal.Civil.Metric.Lunar
  | .chinese => .chinese
  | .dangi => .dangi

def lookup (c : Calendar) (ms : Int) : Option Fields := do
  let day := ms / Dates.dayMs
  let (year,z) ← Temporal.Civil.Metric.locate c.lunar day
  let (month,date) ← Temporal.Civil.locate z.widths (day-z.start).toNat
  let code := z.code month
  guard (!code.leap)
  return ⟨year.toNat, code.number, date⟩

def proven (c : Calendar) (y : Year) :=
  lookup c (millis y.start) = some { y.data with day:=1 } ∧
  lookup c y.stamp = some y.data

theorem provider (c : Calendar) (y : Year) (supported : y.available c = true) :
    proven c y := by
  cases c <;> cases y <;> try cases supported
  all_goals exact ⟨by kernel_rfl, by kernel_rfl⟩

end JsProof.Objects.Intl.LunarFields
