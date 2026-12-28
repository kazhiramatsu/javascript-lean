import ObjectTemporalISO

/-!
A bounded projection of the Intl calendar provider. The day of the
first month and the length of a year use the calendar's extended year,
independently of era labels. The interval for the Persian calculation
ends before ICU's first correction to the 33 year rule. Calendar origins
are deliberately arbitrary here. Only differences of starts are observed.
-/
set_option backward.match.sparseCases false
namespace JsProof.Objects.Temporal.CalendarYear

inductive Calendar where
  | gregory | japanese | buddhist | roc | indian | coptic | ethioaa | ethiopic
  | civil | tbla | persian
  deriving Repr, DecidableEq, Lean.ToExpr

def Calendar.name : Calendar → String
  | .gregory => "gregory"
  | .japanese => "japanese"
  | .buddhist => "buddhist"
  | .roc => "roc"
  | .indian => "indian"
  | .coptic => "coptic"
  | .ethioaa => "ethioaa"
  | .ethiopic => "ethiopic"
  | .civil => "islamic-civil"
  | .tbla => "islamic-tbla"
  | .persian => "persian"

def ofName : String → Option Calendar
  | "gregory" => some .gregory
  | "japanese" => some .japanese
  | "buddhist" => some .buddhist
  | "roc" => some .roc
  | "indian" => some .indian
  | "coptic" => some .coptic
  | "ethioaa" => some .ethioaa
  | "ethiopic" => some .ethiopic
  | "islamic-civil" => some .civil
  | "islamic-tbla" => some .tbla
  | "persian" => some .persian
  | _ => none

theorem roundtrip (c : Calendar) : ofName c.name = some c := by cases c <;> rfl

def Calendar.interval : Calendar → Nat × Nat
  | .gregory | .japanese => (1800,2300)
  | .buddhist => (2343,2843)
  | .roc => (1,389)
  | .indian => (1800,2200)
  | .coptic => (1600,2000)
  | .ethioaa => (7300,7700)
  -- Extended Amete Alem years before the Amete Mihret epoch use
  -- negative provider indices. start and extra both use floor division.
  | .ethiopic => (1800,7700)
  | .civil | .tbla => (1300,1600)
  | .persian => (1300,1500)

def Calendar.covers (c : Calendar) (y : Nat) : Bool :=
  decide (c.interval.1 ≤ y ∧ y < c.interval.2)

inductive Pattern where
  | western | indian | alexandrian | tabular | persian
  deriving DecidableEq, Lean.ToExpr

def Calendar.pattern : Calendar → Pattern
  | .gregory | .japanese | .buddhist | .roc => .western
  | .indian => .indian
  | .coptic | .ethioaa | .ethiopic => .alexandrian
  | .civil | .tbla => .tabular
  | .persian => .persian

def Calendar.index : Calendar → Int → Int
  | .buddhist, y => y - 543
  | .roc, y => y + 1911
  | .indian, y => y + 78
  | .ethioaa, y | .ethiopic, y => y - 5500
  | _, y => y

def Pattern.extra : Pattern → Int → Bool
  | .western, y | .indian, y => leap y
  | .alexandrian, y => decide (y % 4 = 3)
  | .tabular, y => decide ((14 + 11*y) % 30 < 11)
  | .persian, y => decide ((25*y + 11) % 33 < 8)

def Pattern.start : Pattern → Int → Int
  | .western, y => beforeYear y
  | .indian, y => beforeYear y + 80
  | .alexandrian, y => 365*y + y/4
  | .tabular, y => 354*y + (11*y+3)/30
  | .persian, y => 365*y + (8*y-12)/33

def Pattern.widths : Pattern → Bool → List Nat
  | .western, b => [31,if b then 29 else 28,31,30,31,30,31,31,30,31,30,31]
  | .indian, b => [if b then 31 else 30,31,31,31,31,31,30,30,30,30,30,30]
  | .alexandrian, b => [30,30,30,30,30,30,30,30,30,30,30,30,if b then 6 else 5]
  | .tabular, b => [30,29,30,29,30,29,30,29,30,29,30,if b then 30 else 29]
  | .persian, b => [31,31,31,31,31,31,30,30,30,30,30,if b then 30 else 29]

def Pattern.months : Pattern → Nat
  | .alexandrian => 13
  | _ => 12

def Pattern.length (p : Pattern) (b : Bool) : Nat :=
  (if p = .tabular then 354 else 365) + (if b then 1 else 0)

theorem total (p : Pattern) (b : Bool) : (p.widths b).sum = p.length b := by
  cases p <;> cases b <;> rfl

theorem count (p : Pattern) (b : Bool) : (p.widths b).length = p.months := by
  cases p <;> cases b <;> rfl

theorem first_day (p : Pattern) (b : Bool) :
    ∃ n t, p.widths b = n :: t ∧ 1 ≤ n := by
  cases p <;> cases b <;> exact ⟨_,_,rfl,by decide⟩

def Calendar.isLeap (c : Calendar) (y : Nat) := c.pattern.extra (c.index y)
def Calendar.first (c : Calendar) (y : Nat) := c.pattern.start (c.index y)
def Calendar.days (c : Calendar) (y : Nat) := c.pattern.length (c.isLeap y)
def Calendar.widths (c : Calendar) (y : Nat) := c.pattern.widths (c.isLeap y)

end JsProof.Objects.Temporal.CalendarYear
