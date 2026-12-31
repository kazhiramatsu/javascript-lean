import ObjectDateEdit
import ObjectIntlLunarCycleYear

/-!
Under the UTC assumption, start from Date(0) under new, set the full
year, zero-based month and date, then set all time components. In
particular ISO year zero is not converted to 1900. Validate each
supported year independently of calendar choice and displayed text.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.CivilEra
open Dates (Epoch edit)
open DatePrimitive (millis)

inductive Year where
  | ym6000 | ym5550 | ym3800 | ym600 | ym100 | y0 | y70 | y250 | y600 | y1850 | y1880 | y1900 | y1920 | y1930 | y1990 | y2025
  deriving Repr, Lean.ToExpr, DecidableEq

def Year.iso : Year → Int
  | .ym6000 => -6000
  | .ym5550 => -5550
  | .ym3800 => -3800
  | .ym600 => -600
  | .ym100 => -100
  | .y0 => 0
  | .y70 => 70
  | .y250 => 250
  | .y600 => 600
  | .y1850 => 1850
  | .y1880 => 1880
  | .y1900 => 1900
  | .y1920 => 1920
  | .y1930 => 1930
  | .y1990 => 1990
  | .y2025 => 2025

def Year.read : Int → Option Year
  | -6000 => some .ym6000
  | -5550 => some .ym5550
  | -3800 => some .ym3800
  | -600 => some .ym600
  | -100 => some .ym100
  | 0 => some .y0
  | 70 => some .y70
  | 250 => some .y250
  | 600 => some .y600
  | 1850 => some .y1850
  | 1880 => some .y1880
  | 1900 => some .y1900
  | 1920 => some .y1920
  | 1930 => some .y1930
  | 1990 => some .y1990
  | 2025 => some .y2025
  | _ => none

def Year.date (y : Year) : Dates.Parts := {year:=y.iso,month:=5,day:=15}
def Year.time (y : Year) := millis y.date
def Year.epoch (y : Year) := Epoch.finite y.time

def Setters (y : Year) :=
  edit (.set false .fullYear) (.finite 0) [.finite y.iso,.finite 5,.finite 15] =
    some (.store y.epoch) ∧
  edit (.set false .hours) y.epoch [.finite 0,.finite 0,.finite 0,.finite 0] =
    some (.store y.epoch)

theorem invert (y) : Year.read (Year.iso y) = some y := by cases y <;> rfl

theorem set (y : Year) : Setters y := by
  cases y <;> exact ⟨by kernel_rfl,by kernel_rfl⟩

theorem converted (y : Year) : LunarCycle.Received y.time := by
  have valid : y.epoch.Valid := by cases y <;> unfold Year.epoch Dates.Epoch.Valid <;> decide
  exact LunarCycle.received valid

end JsProof.Objects.Intl.CivilEra
