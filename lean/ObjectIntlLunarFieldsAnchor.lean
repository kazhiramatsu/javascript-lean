import ObjectIntlLunarFieldsEntries
import ObjectDateCanonical
import ObjectIntlDatePrimitive
import Test262Reflexivity

/-!
The locale-data boundary is a finite set of anchor days in the reflected
Chinese and Dangi calendars. Month number and related Gregorian year at
the anchor are inputs. Convert the selected UTC civil date to a real
instant and determine its day by a difference of day numbers. Every
offset is less than 29 days. No claim about computing new moons.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.LunarFields
open Values (Text)
open Options (ascii)
open DatePrimitive (millis)

inductive Calendar where
  | chinese | dangi
  deriving Repr, Lean.ToExpr, DecidableEq

def Calendar.name : Calendar → String
  | .chinese => "chinese"
  | .dangi => "dangi"

inductive Year where
  | y19 | y20 | y205 | y21
  deriving Repr, Lean.ToExpr, DecidableEq

def Year.input : Year → Text
  | .y19 => ascii "1900-01-01T00:00Z"
  | .y20 => ascii "2000-01-01T00:00Z"
  | .y205 => ascii "2050-01-01T00:00Z"
  | .y21 => ascii "2100-01-01T00:00Z"

def Year.value : Year → Int
  | .y19 => 1900
  | .y20 => 2000
  | .y205 => 2050
  | .y21 => 2100

def Year.available (c : Calendar) : Year → Bool
  | .y205 => decide (c = .dangi)
  | .y21 => decide (c = .chinese)
  | _ => true

def Year.stamp (y : Year) := millis {year:=y.value, month:=0}

def Year.start : Year → Dates.Parts
  | .y19 => {year:=1900,month:=0}
  | .y20 => {year:=1999,month:=11,day:=8}
  | .y205 => {year:=2049,month:=11,day:=25}
  | .y21 => {year:=2099,month:=11,day:=12}

def Year.month : Year → Nat
  | .y19 | .y205 => 12
  | .y20 | .y21 => 11

def Year.age (y : Year) := (y.stamp - millis y.start) / Dates.dayMs
def Year.data (y : Year) : Fields := ⟨(y.value-1).toNat,y.month,y.age.toNat+1⟩

structure Anchor (y : Year) : Prop where
  source : Dates.Canonical.Parsed y.input (.finite y.stamp)
  valid : (Dates.Epoch.finite y.stamp).Valid
  age : 0 ≤ y.age ∧ y.age < 29
  exact : y.stamp = millis y.start + y.age * Dates.dayMs

theorem anchor (y : Year) : Anchor y := by
  have input : Dates.Canonical.parse y.input = some (.finite y.stamp) := by
    cases y <;> kernel_rfl
  have parsed := Dates.Canonical.parsed input
  refine ⟨parsed,parsed.valid,?_,?_⟩
  · cases y <;> decide
  · cases y <;> kernel_rfl

end JsProof.Objects.Intl.LunarFields
