import Test262TemporalTypesError

/-!
Property names for calendar, time and duration conversions. The parser
will supply distinct fields in reverse source order, so the last write
is the outermost put.
-/
set_option backward.match.sparseCases false
set_option maxRecDepth 18000
namespace JsProof.Test262.TemporalTypes
open Objects Objects.Temporal
open TemporalInvalid (Realm Site Ready Live)
open GeneratorMeta (V key ascii)
open Values (Text Datum)

inductive Part where
  | calendar | day | hour | microsecond | millisecond | minute | month | monthCode
  | nanosecond | offset | second | timeZone | year | days | hours | microseconds
  | milliseconds | minutes | months | nanoseconds | seconds | weeks | years | era | eraYear
  deriving DecidableEq, Lean.ToExpr

def Part.name : Part → String
  | .calendar => "calendar"
  | .day => "day"
  | .hour => "hour"
  | .microsecond => "microsecond"
  | .millisecond => "millisecond"
  | .minute => "minute"
  | .month => "month"
  | .monthCode => "monthCode"
  | .nanosecond => "nanosecond"
  | .offset => "offset"
  | .second => "second"
  | .timeZone => "timeZone"
  | .year => "year"
  | .days => "days"
  | .hours => "hours"
  | .microseconds => "microseconds"
  | .milliseconds => "milliseconds"
  | .minutes => "minutes"
  | .months => "months"
  | .nanoseconds => "nanoseconds"
  | .seconds => "seconds"
  | .weeks => "weeks"
  | .years => "years"
  | .era => "era"
  | .eraYear => "eraYear"

def part : String → Option Part
  | "calendar" => some .calendar
  | "day" => some .day
  | "hour" => some .hour
  | "microsecond" => some .microsecond
  | "millisecond" => some .millisecond
  | "minute" => some .minute
  | "month" => some .month
  | "monthCode" => some .monthCode
  | "nanosecond" => some .nanosecond
  | "offset" => some .offset
  | "second" => some .second
  | "timeZone" => some .timeZone
  | "year" => some .year
  | "days" => some .days
  | "hours" => some .hours
  | "microseconds" => some .microseconds
  | "milliseconds" => some .milliseconds
  | "minutes" => some .minutes
  | "months" => some .months
  | "nanoseconds" => some .nanoseconds
  | "seconds" => some .seconds
  | "weeks" => some .weeks
  | "years" => some .years
  | "era" => some .era
  | "eraYear" => some .eraYear
  | _ => none

theorem spelling (k : Part) : part k.name = some k := by cases k <;> rfl

def Part.key (k : Part) : Key := GeneratorMeta.key k.name

def parts : List Part :=
  [.calendar,.day,.hour,.microsecond,.millisecond,.minute,.month,.monthCode,
   .nanosecond,.offset,.second,.timeZone,.year,.days,.hours,.microseconds,
   .milliseconds,.minutes,.months,.nanoseconds,.seconds,.weeks,.years,.era,.eraYear]

def named (k : Key) := parts.find? (fun p => decide (p.key = k))

theorem named_key (p : Part) : named p.key = some p := by cases p <;> rfl

theorem apart {a b : Part} (h : a ≠ b) : a.key ≠ b.key := by
  intro eq
  have same := congrArg named eq
  rw [named_key,named_key] at same
  exact h (Option.some.inj same)

inductive Atom where
  | int (z : Int)
  | inf
  | text (x : Text)
  deriving Lean.ToExpr

def Atom.value : Atom → V
  | .int z => .primitive (.number (.ofInt z))
  | .inf => .primitive (.number .posInfinity)
  | .text x => .primitive (.text x)

def Atom.data (a : Atom) : Descriptor := .data a.value true true true

abbrev Bag := List (Part × Atom)

def lookup (k : Part) : Bag → Option Atom
  | [] => none
  | (name,a)::rest => if k = name then some a else lookup k rest

def build (r : Realm) : Bag → Object
  | [] => {prototype := some r.objectProto}
  | (name,a)::rest => (build r rest).put name.key a.data

theorem owns (r : Realm) (xs : Bag) (k : Part) :
    (build r xs).own k.key = (lookup k xs).map Atom.data := by
  induction xs with
  | nil => rfl
  | cons pair xs ih =>
    obtain ⟨name,a⟩ := pair
    rw [lookup,build]
    by_cases h : k = name
    · rw [ite_eq_left h,h,Object.own_put]; rfl
    · rw [ite_eq_right h,Object.own_put_other _ (apart h)]
      exact ih

theorem parent (r : Realm) (xs : Bag) : (build r xs).prototype = some r.objectProto := by
  induction xs with
  | nil => rfl
  | cons pair xs ih => obtain ⟨_,_⟩ := pair; exact ih

end JsProof.Test262.TemporalTypes
