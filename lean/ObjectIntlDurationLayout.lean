import ObjectIntlDurationProjection
import ObjectIntlListParts

/-!
ECMA-402 §§13.5.9–15. Record each call on the exact mathematical input and all relevant presentation choices. Amounts use integer billionths, preserving an independently requested negative zero. A separator is a literal and carries no unit.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.Duration.Render
open Values (Text)
open Styles (Form Setting Display)
open Options (ascii)

/-- Canonical display options for the decimal or standalone-unit path.
none for precision leaves ordinary NumberFormat defaults in force.
A range requests roundingMode trunc. -/
structure NumberCall where
  unit : Text
  style : Form
  amount : Int
  negativeZero : Bool
  hideSign : Bool
  precision : Option (Nat × Nat)
  deriving Repr, DecidableEq

def NumberCall.twoDigits (n : NumberCall) := n.style == .twoDigit
def NumberCall.withGrouping (n : NumberCall) := !Styles.numeric n.style
def NumberCall.standalone (n : NumberCall) :=
  if n.withGrouping then some (n.unit,n.style) else none

inductive Piece where
  | number (n : NumberCall)
  | separator (text : Text)
  deriving Repr, DecidableEq

abbrev Group := List Piece
structure Plan where
  style : Form
  blocks : List Group
  deriving Repr, DecidableEq

def billion : Int := 1000000000

def amount (d : Record) : Axis → Int
  | .years => d.years
  | .months => d.months
  | .weeks => d.weeks
  | .days => d.days
  | .hours => d.hours
  | .minutes => d.minutes
  | .seconds => d.seconds
  | .milliseconds => d.milliseconds
  | .microseconds => d.microseconds
  | .nanoseconds => d.nanoseconds

def singular : Axis → String
  | .years => "year"
  | .months => "month"
  | .weeks => "week"
  | .days => "day"
  | .hours => "hour"
  | .minutes => "minute"
  | .seconds => "second"
  | .milliseconds => "millisecond"
  | .microseconds => "microsecond"
  | .nanoseconds => "nanosecond"

def negative (d : Record) := d.fields.any (fun z => decide (z < 0))
def grouping (f : Form) := if f = .digital then Form.short else f
def precision (d : Option Nat) := (d.getD 0,d.getD 9)

def setting (s : Styles.Slots) (k : Axis) : Setting :=
  ((s.pairs.find? (fun a => a.1 == k)).map Prod.snd).getD ⟨.short,.auto⟩

def showZero (s : Styles.Slots) (k : Axis) := (setting s k).display == .always

structure Separators where
  hours : Text
  minutes : Text
  deriving DecidableEq

def colon : Separators := ⟨ascii ":",ascii ":"⟩

end JsProof.Objects.Intl.Duration.Render
