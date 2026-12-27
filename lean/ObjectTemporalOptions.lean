import ObjectTemporal

/-!
Exact string inputs to Temporal's option readers. The unit vocabulary
includes both grammatical numbers. Group restrictions are a later
decision, after the independent reads specified by each algorithm.
Missing properties in the selected fragments use their defaults.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Temporal.Options
open Values (Text)

inductive Field where
  | largestUnit | smallestUnit | unit | relativeTo | roundingIncrement | roundingMode
  | calendarName | fractionalSecondDigits | offset | timeZone | timeZoneName
  | overflow | disambiguation
  deriving DecidableEq, Repr, Lean.ToExpr

def Field.name : Field → String
  | .largestUnit => "largestUnit"
  | .smallestUnit => "smallestUnit"
  | .unit => "unit"
  | .relativeTo => "relativeTo"
  | .roundingIncrement => "roundingIncrement"
  | .roundingMode => "roundingMode"
  | .calendarName => "calendarName"
  | .fractionalSecondDigits => "fractionalSecondDigits"
  | .offset => "offset"
  | .timeZone => "timeZone"
  | .timeZoneName => "timeZoneName"
  | .overflow => "overflow"
  | .disambiguation => "disambiguation"

def ascii (s : String) : Text := s.toByteArray.data.toList.map UInt8.toNat

def oneOf (x : Text) (names : List String) : Bool := names.any (fun y => x == ascii y)

inductive Measure where
  | year | month | week | day | hour | minute | second
  | millisecond | microsecond | nanosecond
  deriving DecidableEq, Repr, Lean.ToExpr

def Measure.name : Measure → String
  | .year => "year"
  | .month => "month"
  | .week => "week"
  | .day => "day"
  | .hour => "hour"
  | .minute => "minute"
  | .second => "second"
  | .millisecond => "millisecond"
  | .microsecond => "microsecond"
  | .nanosecond => "nanosecond"

def measures : List Measure :=
  [.year,.month,.week,.day,.hour,.minute,.second,.millisecond,.microsecond,.nanosecond]

def unitName (x : Text) : Option Measure :=
  measures.find? (fun m => x == ascii m.name || x == ascii m.name ++ [115])

inductive Group where
  | all | dates | months | times | dayTime | minuteTime | secondTime
  deriving DecidableEq, Repr, Lean.ToExpr

def Measure.date : Measure → Bool
  | .year | .month | .week | .day => true
  | _ => false

def Group.contains (g : Group) (m : Measure) : Bool :=
  match g with
  | .all => true
  | .dates => m.date
  | .months => decide (m = .year ∨ m = .month)
  | .times => !m.date
  | .dayTime => !m.date || decide (m = .day)
  | .minuteTime => !m.date && decide (m ≠ .hour)
  | .secondTime => !m.date && decide (m ≠ .hour ∧ m ≠ .minute)

/-- An unmodeled conversion cannot supply a RangeError. -/
inductive Decision where
  | next | outOfRange | unknown
  deriving Repr, DecidableEq, Lean.ToExpr

def accept (ok : Bool) := if ok then Decision.next else .outOfRange

def read (display : Bool) (x : Text) : Field → Decision
  | .largestUnit | .smallestUnit | .unit => accept (x == ascii "auto" || (unitName x).isSome)
  | .roundingMode =>
    accept (oneOf x ["ceil","floor","expand","trunc","halfCeil","halfFloor","halfExpand","halfTrunc","halfEven"])
  | .calendarName => accept (oneOf x ["auto","always","never","critical"])
  | .timeZoneName => accept (oneOf x ["auto","never","critical"])
  | .offset => accept (oneOf x (if display then ["auto","never"] else ["use","prefer","ignore","reject"]))
  | .fractionalSecondDigits => accept (x == ascii "auto")
  | .overflow => accept (oneOf x ["constrain","reject"])
  | .disambiguation => accept (oneOf x ["compatible","earlier","later","reject"])
  | .relativeTo | .roundingIncrement | .timeZone => .unknown

def validate (key : Field) (x : Text) (g : Group) : Decision :=
  if x == ascii "auto" then accept (decide (key = .largestUnit))
  else
    match unitName x with
    | some m => accept (g.contains m)
    | none => .unknown

theorem singular_plural (m : Measure) :
    unitName (ascii m.name) = some m ∧ unitName (ascii m.name ++ [115]) = some m := by
  cases m <;> decide

theorem invalid_not_group {x} (h : read false x .smallestUnit = .outOfRange) (g : Group) :
    validate .smallestUnit x g = .unknown := by
  unfold read accept at h
  unfold validate
  cases a : (x == ascii "auto") <;> cases b : unitName x <;>
    simp only [a,b,Option.isSome,Bool.false_or,Bool.true_or,Bool.false_eq_true,ite_true,ite_false] at h ⊢ <;> cases h

end JsProof.Objects.Temporal.Options
