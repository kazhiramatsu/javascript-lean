import ObjectTemporalExactDifference
import ObjectTemporalStrings

/-!
Format civil date and time fields as UTF-16 code units. Fixed widths
include trailing zeros. Automatic precision removes only the trailing
fraction zeros and suppresses an empty decimal separator.
-/
set_option backward.match.sparseCases false
set_option Elab.async false
set_option maxRecDepth 25000
set_option exponentiation.threshold 4096
namespace JsProof.Objects.Temporal.Render
open Rounding (Civil orient toward)
open Options (Measure ascii)
open Values (Text)

def decimal (n : Nat) : Text := (Nat.toDigits 10 n).map Char.toNat

def digits (width n : Nat) : Text :=
  let ds := decimal n
  List.replicate (width-ds.length) 48 ++ ds

def year (y : Int) : Text :=
  if 0 ≤ y ∧ y ≤ 9999 then digits 4 y.toNat
  else (if y < 0 then 45 else 43) :: digits 6 y.natAbs

def yearMonth (d : Date) := year d.year ++ [45] ++ digits 2 d.month

def monthDay (d : Date) := digits 2 d.month ++ [45] ++ digits 2 d.day

def date (d : Date) := year d.year ++ [45] ++ monthDay d

inductive Precision where
  | auto | minute | second | milli | micro | nano
  deriving Repr, Lean.ToExpr, DecidableEq

def precision : Measure → Option Precision
  | .minute => some .minute
  | .second => some .second
  | .millisecond => some .milli
  | .microsecond => some .micro
  | .nanosecond => some .nano
  | _ => none

def Precision.width : Precision → Nat
  | .milli => 3
  | .micro => 6
  | .auto | .nano => 9
  | _ => 0

def Precision.measure : Precision → Measure
  | .minute => .minute
  | .second => .second
  | .milli => .millisecond
  | .micro => .microsecond
  | .auto | .nano => .nanosecond

def fraction (p : Precision) (n : Nat) : Text :=
  let full := digits 9 n
  let ds := if p = .auto then (full.reverse.dropWhile (· == 48)).reverse else full.take p.width
  if ds.isEmpty then [] else 46 :: ds

def subsecond (t : Time) := (t.millisecond * 1000 + t.microsecond) * 1000 + t.nanosecond

def time (p : Precision) (t : Time) : Text :=
  let head := digits 2 t.hour ++ [58] ++ digits 2 t.minute
  if p = .minute then head else head ++ [58] ++ digits 2 t.second ++ fraction p (subsecond t)

def combined (p : Precision) (c : Civil) := date c.date ++ [84] ++ time p c.time

theorem inverse {u : Measure} {p : Precision} (eq : precision u = some p) : p.measure = u := by
  cases u <;> cases eq <;> rfl

theorem widths (p : Precision) : p.width ≤ 9 := by cases p <;> decide

end JsProof.Objects.Temporal.Render
