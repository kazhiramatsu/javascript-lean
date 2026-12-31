import ObjectIntlClockDigitsAlphabet
import ObjectIntlZoneClockTime
import ObjectIntlDateAccess
import ObjectStringSearch

/-!
English h12 number patterns. The Date is created once. Every field comes
from that instant, including trailing millisecond zeros. Only the numeral
alphabet and its decimal mark vary between the four locales.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Objects.Intl.ClockDigits
open Values (Text)
open DatePrimitive (millis)
open Options (ascii)
open ZoneClock (hour minute)
open Strings (Search)

inductive Form where
  | plain | fractional | two | seconds
  deriving Repr, Lean.ToExpr, DecidableEq

def forms := [Form.plain,.fractional,.two,.seconds]

def width (f : Form) := if f = .two then "2-digit" else "numeric"

def settings (f : Form) : Digits.Access.Entries :=
  let w := Value.primitive (.text (ascii (width f)))
  if f = .seconds then [("second",w)] else
    [("hour",w),("minute",w),("second",w)] ++
      (if f = .fractional then [("fractionalSecondDigits",.primitive (.number (.ofNat 3)))] else [])

def second (t : Int) := (t / 1000 % 60).toNat
def fraction (t : Int) := (t % 1000).toNat

def time (k : Kind) (f : Form) (t : Int) :=
  let h := DayPeriod.hour12 (hour t)
  let hh := if f = .two then padded k h else normal k h
  let mm := padded k (minute t)
  let ss := padded k (second t)
  let n := fraction t
  let tail := if f = .fractional then decimal k ++ glyph k (n/100) ++ padded k (n%100) else []
  let period := if hour t < 12 then ascii " AM" else ascii " PM"
  if f = .seconds then normal k (second t) else hh ++ [58] ++ mm ++ [58] ++ ss ++ tail ++ period

def contains (s needle : Text) :=
  (Strings.Occurrence.first s needle (Search.clamp s .posZero)).isSome

structure Found (s needle : Text) : Prop where
  includes : Search.answer s needle .posZero .includes = .flag true
  index : ∃ j, Strings.Occurrence.At s needle j

theorem found {s needle} (ok : contains s needle = true) : Found s needle := by
  obtain ⟨i,_,hit⟩ := (Search.matches_any _).mp ok
  exact ⟨congrArg Values.Datum.flag ok,i,hit⟩

structure Bounded (t : Int) : Prop where
  earliest : hour t < 24
  minutes : minute t < 60
  seconds : second t < 60
  millis : fraction t < 1000

theorem bounded (t : Int) : Bounded t :=
  ⟨ZoneClock.reduced _ _ (by decide),ZoneClock.reduced _ _ (by decide),
    ZoneClock.reduced _ _ (by decide),ZoneClock.reduced _ _ (by decide)⟩

end JsProof.Objects.Intl.ClockDigits
