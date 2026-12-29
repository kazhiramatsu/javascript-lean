import ObjectTemporalMonth

/-!
A bounded Intl calendar provider for civil date fields. Signed extended
years are needed on both sides of an era boundary. The arithmetic
calendars reuse the year-start and width rules. Exceptional tables are
provider inputs and are checked separately in the native runtime.

The Hebrew year starts use the arithmetic calendar in Calendrical
Calculations, with floor division throughout. The epoch is R.D. -1373427
and 1970-01-01 is R.D. 719163.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Temporal.Civil

inductive System where
  | fixed (c : CalendarYear.Calendar)
  | hebrew | chinese | dangi | umalqura
  deriving DecidableEq, Repr, Lean.ToExpr

def System.name : System → String
  | .fixed c => c.name
  | .hebrew => "hebrew"
  | .chinese => "chinese"
  | .dangi => "dangi"
  | .umalqura => "islamic-umalqura"

def ofName : String → Option System
  | "hebrew" => some .hebrew
  | "chinese" => some .chinese
  | "dangi" => some .dangi
  | "islamic-umalqura" => some .umalqura
  | x => (CalendarYear.ofName x).map .fixed

theorem roundtrip (s : System) : ofName s.name = some s := by
  cases s with
  | fixed c => cases c <;> rfl
  | _ => rfl

structure Year where
  start : Int
  widths : List Nat
  leapAfter : Option Nat := none
  deriving Repr, DecidableEq, Lean.ToExpr

def arithmetic (c : CalendarYear.Calendar) (y : Int) : Year :=
  let index := c.index y
  ⟨c.pattern.start index + c.origin,c.pattern.widths (c.pattern.extra index),none⟩

theorem compatible (c : CalendarYear.Calendar) (y : Nat) :
    arithmetic c y = ⟨c.epoch y,c.widths y,none⟩ := rfl

def monthsBefore (y : Int) := (235 * y - 234) / 19

-- Apply the weekday postponement, then the two exceptional postponements
-- that would otherwise give a year of 356 or 382 days.
def molad (y : Int) : Int :=
  let n := monthsBefore y
  let d := 29*n + (12084 + 13753*n) / 25920
  if (3*(d+1)) % 7 < 3 then d+1 else d

def tishrei (y : Int) : Int :=
  let first := molad y
  let delay := if molad (y+1) - first = 356 then 2
    else if first - molad (y-1) = 382 then 1 else 0
  first + delay - 1373427 - 719163

def hebrewYear (y : Int) : Year :=
  let first := tishrei y
  let n := tishrei (y+1) - first
  let leap := monthsBefore (y+1) - monthsBefore y = 13
  let heshvan := if n % 10 = 5 then 30 else 29
  let kislev := if n % 10 = 3 then 29 else 30
  ⟨first,[30,heshvan,kislev,29,30] ++ (if leap then [30] else []) ++
    [29,30,29,30,29,30,29],if leap then some 5 else none⟩

-- These two providers agree for this particular lunar year. A table
-- includes every month, even when a client reads only a single date.
def lunar1981 : Year :=
  ⟨(Date.mk 1981 2 5).epochDays,[29,30,29,29,30,29,29,30,30,29,30,30],none⟩

def umm1447 : Year :=
  ⟨(Date.mk 2025 6 26).epochDays,[30,29,30,30,30,29,30,29,30,29,30,29],none⟩

def System.plan (s : System) (y : Int) : Option Year := do
  guard (-5000 ≤ y ∧ y ≤ 10000)
  match s with
  | .fixed c =>
    if c = .persian then guard (c.covers y.toNat)
    return arithmetic c y
  | .hebrew =>
    guard (1 ≤ y)
    let z := hebrewYear y
    guard (tishrei (y+1) - z.start = (z.widths.sum : Int))
    return z
  | .chinese | .dangi =>
    guard (y = 1981)
    return lunar1981
  | .umalqura =>
    if y < 1300 then return arithmetic .civil y
    guard (y = 1447)
    return umm1447

end JsProof.Objects.Temporal.Civil
