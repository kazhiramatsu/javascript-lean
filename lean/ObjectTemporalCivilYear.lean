import ObjectTemporalMonth
import ObjectTemporalCalendarData
import ObjectTemporalCivilQing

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
  | hebrew | chinese | dangi | umalqura | iso
  deriving DecidableEq, Repr, Lean.ToExpr

def System.name : System → String
  | .fixed c => c.name
  | .iso => "iso8601"
  | .hebrew => "hebrew"
  | .chinese => "chinese"
  | .dangi => "dangi"
  | .umalqura => "islamic-umalqura"

/-- Explicit non-ISO names used by the Intl calendar readers. -/
def ofName : String → Option System
  | "hebrew" => some .hebrew
  | "chinese" => some .chinese
  | "dangi" => some .dangi
  | "islamic-umalqura" => some .umalqura
  | x => (CalendarYear.ofName x).map .fixed

/-- ISO is also available as the implicit calendar of a bare property bag. -/
def identify : String → Option System
  | "iso8601" => some .iso
  | name => ofName name

theorem roundtrip (s : System) : identify s.name = some s := by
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

/-- Each bit chooses between a 29-day and a 30-day month. -/
def unpack : Nat → Nat → List Nat
  | 0,_ => []
  | n+1,bits => (29+bits%2) :: unpack n (bits/2)

theorem count (n bits : Nat) : (unpack n bits).length = n := by
  induction n generalizing bits with
  | zero => rfl
  | succ n ih => rw [unpack,List.length_cons,ih]

def expand (r : CalendarData.Row) : Year :=
  let (start,bits,after) := r
  let leap := if after = 0 then none else some after
  ⟨start,unpack (if leap.isSome then 13 else 12) bits,leap⟩

theorem month_count (r : CalendarData.Row) :
    (expand r).widths.length = if (expand r).leapAfter.isSome then 13 else 12 :=
  count _ _

def rowAt : List CalendarData.Row → Nat → Option Year
  | [],_ => none
  | row::_,0 => some (expand row)
  | _::tail,i+1 => rowAt tail i

def table (rows : List CalendarData.Row) (first y : Int) : Option Year :=
  if y < first then none else rowAt rows (y-first).toNat

/-- Last year of the simplified rule. The proof below checks every
month and the join with both 1900 tables. -/
def prior : Year := expand (-25892,2733,0)

def System.plan (s : System) (y : Int) : Option Year := do
  -- AA 0 and AA -1 map to extended Ethiopic years -5500 and -5501.
  guard (-10000 ≤ y ∧ y ≤ 10000)
  match s with
  | .iso => return arithmetic .gregory y
  | .fixed c =>
    -- ICU4X uses the 33-year rule through AP 1501, including negative
    -- extended years. Its first irregular correction is at AP 1502.
    if c = .persian then guard (y < 1502)
    return arithmetic c y
  | .hebrew =>
    guard (1 ≤ y)
    let z := hebrewYear y
    guard (tishrei (y+1) - z.start = (z.widths.sum : Int))
    return z
  | .chinese => if y = 1899 then some prior else table CalendarData.chinese 1900 y
  | .dangi => if y = 1899 then some prior else table CalendarData.dangi 1900 y
  | .umalqura =>
    -- The pinned Umm al-Qura provider uses the tabular Friday epoch
    -- on both sides of its inclusive AH 1300 through 1600 table.
    if y < 1300 ∨ y > 1600 then return arithmetic .civil y
    table CalendarData.umm 1300 y

theorem prior_derived :
    Qing.compute 1899 = some (prior.start, ⟨prior.widths,prior.leapAfter,
      prior.start + (prior.widths.sum : Int)⟩) := by rfl

theorem prior_boundary (s : System) (lunar : s = .chinese ∨ s = .dangi) :
    s.plan 1899 = some prior ∧
    (s.plan 1900).map Year.start = some (prior.start + (prior.widths.sum : Int)) := by
  rcases lunar with rfl | rfl <;> exact ⟨rfl,rfl⟩

end JsProof.Objects.Temporal.Civil
