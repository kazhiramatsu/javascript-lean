import Test262Properties

/-! Temporal Stage 4, 21 December 2026, §§2–10.
Generated from https://tc39.es/proposal-temporal/ by test262/temporal-api.mjs.
Expected argument counts stop at the first optional parameter. Keep
constructors, ordinary methods and getter-only properties disjoint. -/
set_option backward.match.sparseCases false

namespace JsProof.Test262.TemporalAPI
open Properties

def constructors : Table := [
  ⟨["Temporal"],"Instant","Instant",1⟩,
  ⟨["Temporal"],"PlainDate","PlainDate",3⟩,
  ⟨["Temporal"],"PlainTime","PlainTime",0⟩,
  ⟨["Temporal"],"PlainDateTime","PlainDateTime",3⟩,
  ⟨["Temporal"],"PlainYearMonth","PlainYearMonth",2⟩,
  ⟨["Temporal"],"PlainMonthDay","PlainMonthDay",2⟩,
  ⟨["Temporal"],"ZonedDateTime","ZonedDateTime",2⟩,
  ⟨["Temporal"],"Duration","Duration",0⟩]

private def named (holder : List String) (n : Nat) (names : List String) : Table :=
  names.map fun name => ⟨holder,name,name,n⟩

def methods : String → Table
  | "Now" =>
    named ["Temporal","Now"] 0 ["timeZoneId","instant","plainDateTimeISO","zonedDateTimeISO","plainDateISO"] ++
    named ["Temporal","Now"] 0 ["plainTimeISO"]
  | "Instant" =>
    named ["Temporal","Instant"] 1 ["from","fromEpochMilliseconds","fromEpochNanoseconds"] ++
    named ["Temporal","Instant"] 2 ["compare"] ++
    named ["Temporal","Instant","prototype"] 1 ["add","subtract","until","since","round"] ++
    named ["Temporal","Instant","prototype"] 1 ["equals","toZonedDateTimeISO"] ++
    named ["Temporal","Instant","prototype"] 0 ["toString","toLocaleString","toJSON","valueOf"]
  | "PlainDate" =>
    named ["Temporal","PlainDate"] 1 ["from"] ++
    named ["Temporal","PlainDate"] 2 ["compare"] ++
    named ["Temporal","PlainDate","prototype"] 0 ["toPlainYearMonth","toPlainMonthDay","toPlainDateTime","toString","toLocaleString"] ++
    named ["Temporal","PlainDate","prototype"] 0 ["toJSON","valueOf"] ++
    named ["Temporal","PlainDate","prototype"] 1 ["add","subtract","with","withCalendar","until"] ++
    named ["Temporal","PlainDate","prototype"] 1 ["since","equals","toZonedDateTime"]
  | "PlainTime" =>
    named ["Temporal","PlainTime"] 1 ["from"] ++
    named ["Temporal","PlainTime"] 2 ["compare"] ++
    named ["Temporal","PlainTime","prototype"] 1 ["add","subtract","with","until","since"] ++
    named ["Temporal","PlainTime","prototype"] 1 ["round","equals"] ++
    named ["Temporal","PlainTime","prototype"] 0 ["toString","toLocaleString","toJSON","valueOf"]
  | "PlainDateTime" =>
    named ["Temporal","PlainDateTime"] 1 ["from"] ++
    named ["Temporal","PlainDateTime"] 2 ["compare"] ++
    named ["Temporal","PlainDateTime","prototype"] 1 ["with","withCalendar","add","subtract","until"] ++
    named ["Temporal","PlainDateTime","prototype"] 1 ["since","round","equals","toZonedDateTime"] ++
    named ["Temporal","PlainDateTime","prototype"] 0 ["withPlainTime","toString","toLocaleString","toJSON","valueOf"] ++
    named ["Temporal","PlainDateTime","prototype"] 0 ["toPlainDate","toPlainTime"]
  | "PlainYearMonth" =>
    named ["Temporal","PlainYearMonth"] 1 ["from"] ++
    named ["Temporal","PlainYearMonth"] 2 ["compare"] ++
    named ["Temporal","PlainYearMonth","prototype"] 1 ["with","add","subtract","until","since"] ++
    named ["Temporal","PlainYearMonth","prototype"] 1 ["equals","toPlainDate"] ++
    named ["Temporal","PlainYearMonth","prototype"] 0 ["toString","toLocaleString","toJSON","valueOf"]
  | "PlainMonthDay" =>
    named ["Temporal","PlainMonthDay"] 1 ["from"] ++
    named ["Temporal","PlainMonthDay","prototype"] 1 ["with","equals","toPlainDate"] ++
    named ["Temporal","PlainMonthDay","prototype"] 0 ["toString","toLocaleString","toJSON","valueOf"]
  | "ZonedDateTime" =>
    named ["Temporal","ZonedDateTime"] 1 ["from"] ++
    named ["Temporal","ZonedDateTime"] 2 ["compare"] ++
    named ["Temporal","ZonedDateTime","prototype"] 1 ["with","withTimeZone","withCalendar","add","subtract"] ++
    named ["Temporal","ZonedDateTime","prototype"] 1 ["until","since","round","equals","getTimeZoneTransition"] ++
    named ["Temporal","ZonedDateTime","prototype"] 0 ["withPlainTime","toString","toLocaleString","toJSON","valueOf"] ++
    named ["Temporal","ZonedDateTime","prototype"] 0 ["startOfDay","toInstant","toPlainDate","toPlainTime","toPlainDateTime"]
  | "Duration" =>
    named ["Temporal","Duration"] 1 ["from"] ++
    named ["Temporal","Duration"] 2 ["compare"] ++
    named ["Temporal","Duration","prototype"] 1 ["with","add","subtract","round","total"] ++
    named ["Temporal","Duration","prototype"] 0 ["negated","abs","toString","toJSON","toLocaleString"] ++
    named ["Temporal","Duration","prototype"] 0 ["valueOf"]
  | _ => []

def getters : String → List String
  | "Instant" =>
    ["epochMilliseconds","epochNanoseconds"]
  | "PlainDate" =>
    ["calendarId","era","eraYear","year","month"] ++
    ["monthCode","day","dayOfWeek","dayOfYear","weekOfYear"] ++
    ["yearOfWeek","daysInWeek","daysInMonth","daysInYear","monthsInYear"] ++
    ["inLeapYear"]
  | "PlainTime" =>
    ["hour","minute","second","millisecond","microsecond"] ++
    ["nanosecond"]
  | "PlainDateTime" =>
    ["calendarId","era","eraYear","year","month"] ++
    ["monthCode","day","hour","minute","second"] ++
    ["millisecond","microsecond","nanosecond","dayOfWeek","dayOfYear"] ++
    ["weekOfYear","yearOfWeek","daysInWeek","daysInMonth","daysInYear"] ++
    ["monthsInYear","inLeapYear"]
  | "PlainYearMonth" =>
    ["calendarId","era","eraYear","year","month"] ++
    ["monthCode","daysInYear","daysInMonth","monthsInYear","inLeapYear"]
  | "PlainMonthDay" =>
    ["calendarId","monthCode","day"]
  | "ZonedDateTime" =>
    ["calendarId","timeZoneId","era","eraYear","year"] ++
    ["month","monthCode","day","hour","minute"] ++
    ["second","millisecond","microsecond","nanosecond","epochMilliseconds"] ++
    ["epochNanoseconds","dayOfWeek","dayOfYear","weekOfYear","yearOfWeek"] ++
    ["hoursInDay","daysInWeek","daysInMonth","daysInYear","monthsInYear"] ++
    ["inLeapYear","offsetNanoseconds","offset"]
  | "Duration" =>
    ["years","months","weeks","days","hours"] ++
    ["minutes","seconds","milliseconds","microseconds","nanoseconds"] ++
    ["sign","blank"]
  | _ => []

end JsProof.Test262.TemporalAPI
