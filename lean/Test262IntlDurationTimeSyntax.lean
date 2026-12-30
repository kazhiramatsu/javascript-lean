import Test262IntlDurationTimeLex

/-!
Separate the current largest unit, value expression and the two
assertion families. Both generators of subsecond inputs remain distinct
even when they yield the same Number.
-/
set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 12000
namespace JsProof.Test262.IntlDurationTime
open Values Objects


open Intl.Duration (Axis)

inductive Period where
  | days | hours | minutes | seconds | milliseconds | microseconds | nanoseconds
  deriving Repr, Lean.ToExpr, DecidableEq

def periods : List Period :=
  [.days,.hours,.minutes,.seconds,.milliseconds,.microseconds,.nanoseconds]

def Period.axis : Period → Axis
  | .days => .days
  | .hours => .hours
  | .minutes => .minutes
  | .seconds => .seconds
  | .milliseconds => .milliseconds
  | .microseconds => .microseconds
  | .nanoseconds => .nanoseconds

def Period.sec : Period → Nat
  | .days => 86400
  | .hours => 3600
  | .minutes => 60
  | _ => 1

inductive Prefix where
  | milli | micro | nano
  deriving Repr, Lean.ToExpr

def Prefix.factor : Prefix → Nat
  | .milli => 1000
  | .micro => 1000000
  | .nano => 1000000000

def Period.sub : Period → Option Prefix
  | .milliseconds => some .milli
  | .microseconds => some .micro
  | .nanoseconds => some .nano
  | _ => none

inductive Formula where
  | coarse (seconds : Nat)
  | seconds
  | multiply (scale : Prefix)
  | literal (scale : Prefix)
  deriving Repr, Lean.ToExpr

def Period.forms (k : Period) : List Formula :=
  match k.sub with
  | some p => [.multiply p,.literal p]
  | none => if k.sec = 1 then [.seconds] else [.coarse k.sec]

structure Program where
  rejected : List Period
  accepted : List Period
  deriving Repr, Lean.ToExpr

def verify (p : Program) : Bool := decide (p.rejected = periods) && decide (p.accepted = periods)
end JsProof.Test262.IntlDurationTime
