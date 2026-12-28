import ObjectTemporalRoundCivil
import ObjectTemporalClockLaw

/-!
Observable Temporal accessor results for ISO dates and UTC instants.
A read receives a slot payload. Brand checks and lookup of the inherited
accessor are separate. A missing property and an undefined era differ.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 22000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Projection
open Values (Text Number)
open Options (ascii)

inductive Scalar where
  | integer (n : Int)
  | big (n : Int)
  | text (s : Text)
  | flag (b : Bool)
  | missing
  deriving Repr, DecidableEq, Lean.ToExpr

def Scalar.value : Scalar → Value
  | .integer n => .primitive (.number (Number.ofInt n))
  | .big n => .primitive (.big n)
  | .text s => .primitive (.text s)
  | .flag b => .primitive (.flag b)
  | .missing => .undef

def Scalar.typeName : Scalar → String
  | .integer _ => "number"
  | .big _ => "bigint"
  | .text _ => "string"
  | .flag _ => "boolean"
  | .missing => "undefined"

def Scalar.safe : Scalar → Bool
  | .integer n => decide (n.natAbs ≤ 2^53)
  | _ => true

def firstSign : List Int → Int
  | [] => 0
  | v::vs => if v < 0 then -1 else if 0 < v then 1 else firstSign vs

def duration (d : Duration) : String → Option Scalar
  | "years" => some (.integer d.years)
  | "months" => some (.integer d.months)
  | "weeks" => some (.integer d.weeks)
  | "days" => some (.integer d.days)
  | "hours" => some (.integer d.hours)
  | "minutes" => some (.integer d.minutes)
  | "seconds" => some (.integer d.seconds)
  | "milliseconds" => some (.integer d.milliseconds)
  | "microseconds" => some (.integer d.microseconds)
  | "nanoseconds" => some (.integer d.nanoseconds)
  | "sign" => some (.integer (firstSign d.fields))
  | "blank" => some (.flag (decide (firstSign d.fields = 0)))
  | _ => none

def clock (t : Time) : String → Option Scalar
  | "hour" => some (.integer t.hour)
  | "minute" => some (.integer t.minute)
  | "second" => some (.integer t.second)
  | "millisecond" => some (.integer t.millisecond)
  | "microsecond" => some (.integer t.microsecond)
  | "nanosecond" => some (.integer t.nanosecond)
  | _ => none

def weekday (d : Date) := (d.epochDays + 3) % 7 + 1

def ordinal (d : Date) : Int := (beforeMonth d.year d.month : Int) + d.day

def length (year : Int) : Int := if leap year then 366 else 365

/-- ISOWeekOfYear. Arithmetic here is signed, including the number of
days remaining until the Thursday of the current week. -/
def isoWeek (d : Date) : Int × Int :=
  let day := ordinal d
  let wd := weekday d
  let week := (day + 7 - wd + 3) / 7
  if week < 1 then
    let jan := weekday ⟨d.year,1,1⟩
    (d.year - 1, if jan = 5 ∨ (jan = 6 ∧ leap (d.year - 1)) then 53 else 52)
  else if week = 53 ∧ length d.year - day < 4 - wd then (d.year + 1,1)
  else (d.year,week)

def monthCode (n : Nat) : Text := [77,48+n/10,48+n%10]

def calendar (d : Date) : String → Option Scalar
  | "calendarId" => some (.text (ascii "iso8601"))
  | "era" | "eraYear" => some .missing
  | "year" => some (.integer d.year)
  | "month" => some (.integer d.month)
  | "monthCode" => some (.text (monthCode d.month))
  | "day" => some (.integer d.day)
  | "dayOfWeek" => some (.integer (weekday d))
  | "dayOfYear" => some (.integer (ordinal d))
  | "weekOfYear" => some (.integer (isoWeek d).2)
  | "yearOfWeek" => some (.integer (isoWeek d).1)
  | "daysInWeek" => some (.integer 7)
  | "daysInMonth" => some (.integer (days d.year d.month))
  | "daysInYear" => some (.integer (length d.year))
  | "monthsInYear" => some (.integer 12)
  | "inLeapYear" => some (.flag (leap d.year))
  | _ => none

def instant (ns : Int) : String → Option Scalar
  | "epochMilliseconds" => some (.integer (Now.millis ns))
  | "epochNanoseconds" => some (.big ns)
  | _ => none

def zoned (ns : Int) : String → Option Scalar
  | "timeZoneId" => some (.text (ascii "UTC"))
  | "offset" => some (.text (ascii "+00:00"))
  | "offsetNanoseconds" => some (.integer 0)
  | "hoursInDay" => some (.integer 24)
  | k => instant ns k <|> do
    let c ← Rounding.utc ns
    clock c.time k <|> calendar c.date k

def read : Payload → String → Option Scalar
  | .instant ns,k => instant ns k
  | .zonedUTC ns,k => zoned ns k
  | .date d,k => calendar d k
  | .dateTime d t,k => clock t k <|> calendar d k
  | .yearMonth d,k =>
    if ["calendarId","era","eraYear","year","month","monthCode","daysInYear",
        "daysInMonth","monthsInYear","inLeapYear"].contains k then calendar d k else none
  | .monthDay d,k =>
    if ["calendarId","monthCode","day"].contains k then calendar d k else none
  | .duration d,k => duration d k
  | .time t,k => clock t k

end JsProof.Objects.Temporal.Projection
