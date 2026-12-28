import ObjectDate

/-!
The eight calendar fields have both local-time and UTC readers.
There is no setDay or setUTCDay. A successful parse must round-trip
the whole method name, including its prefix.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Objects.Dates

inductive Field where
  | date | day | fullYear | hours | milliseconds | minutes | month | seconds
  deriving Repr, DecidableEq, Lean.ToExpr

def Field.name : Field → String
  | .date => "Date"
  | .day => "Day"
  | .fullYear => "FullYear"
  | .hours => "Hours"
  | .milliseconds => "Milliseconds"
  | .minutes => "Minutes"
  | .month => "Month"
  | .seconds => "Seconds"

inductive Method where
  | get (utc : Bool) (field : Field)
  | set (utc : Bool) (field : Field)
  | getTime
  | setTime
  | offset
  deriving Repr, DecidableEq, Lean.ToExpr

def Method.name : Method → String
  | .get utc f => (if utc then "getUTC" else "get") ++ f.name
  | .set utc f => (if utc then "setUTC" else "set") ++ f.name
  | .getTime => "getTime"
  | .setTime => "setTime"
  | .offset => "getTimezoneOffset"

def Method.setter : Method → Bool
  | .set .. | .setTime => true
  | _ => false

def Method.listed : Method → Bool
  | .set _ .day => false
  | _ => true

def Method.read : String → Option Method
  | "getTime" => some .getTime
  | "setTime" => some .setTime
  | "getTimezoneOffset" => some .offset
  | "getDate" => some (.get false .date)
  | "getDay" => some (.get false .day)
  | "getFullYear" => some (.get false .fullYear)
  | "getHours" => some (.get false .hours)
  | "getMilliseconds" => some (.get false .milliseconds)
  | "getMinutes" => some (.get false .minutes)
  | "getMonth" => some (.get false .month)
  | "getSeconds" => some (.get false .seconds)
  | "getUTCDate" => some (.get true .date)
  | "getUTCDay" => some (.get true .day)
  | "getUTCFullYear" => some (.get true .fullYear)
  | "getUTCHours" => some (.get true .hours)
  | "getUTCMilliseconds" => some (.get true .milliseconds)
  | "getUTCMinutes" => some (.get true .minutes)
  | "getUTCMonth" => some (.get true .month)
  | "getUTCSeconds" => some (.get true .seconds)
  | "setDate" => some (.set false .date)
  | "setFullYear" => some (.set false .fullYear)
  | "setHours" => some (.set false .hours)
  | "setMilliseconds" => some (.set false .milliseconds)
  | "setMinutes" => some (.set false .minutes)
  | "setMonth" => some (.set false .month)
  | "setSeconds" => some (.set false .seconds)
  | "setUTCDate" => some (.set true .date)
  | "setUTCFullYear" => some (.set true .fullYear)
  | "setUTCHours" => some (.set true .hours)
  | "setUTCMilliseconds" => some (.set true .milliseconds)
  | "setUTCMinutes" => some (.set true .minutes)
  | "setUTCMonth" => some (.set true .month)
  | "setUTCSeconds" => some (.set true .seconds)
  | _ => none

theorem Method.roundtrip (m : Method) :
    read m.name = (if m.listed then some m else none) := by
  cases m with
  | get u f | set u f => cases u <;> cases f <;> rfl
  | _ => rfl

end JsProof.Objects.Dates
