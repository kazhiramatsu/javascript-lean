import Test262TemporalFieldEvents

/-!
Order-sensitive arguments for Temporal composition. Only the time
component names are read when converting to PlainTime. For the nested
form, the first observer returns the inner proxy unchanged. Reference 9
identifies that opaque proxy outside the outer observer's local slots
0 through 8. No local closure executes on its behalf.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalComposeEvents
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open GeneratorMeta (V ascii key)
open TemporalLex (Reader take word string endTest)
open TemporalInvalid (Realm Site Live Ready New MemberLookup Enters)
open TemporalBagEvents (Bag Scalar Events Hint Steps Reads events verify results checkLog log_eq)
open TemporalStringPrecision (Bound bound)
open TemporalTypes (Part TypeErrorInfo Global Caught)
open Rounding (Civil)
open TemporalFieldEvents (numeric Converted converted computed Resolved resolved accesses
  Fresh)
open TemporalBagEvents.Read (binding clear compare empty bag array)

/-- Each argument shape fixes its member and which input properties
are relevant. The outer bag of a nested call is separate from the
plainTime proxy it returns. -/
inductive Mode where
  | replace | combine | year | day | zone | nested (outer : Bag)
  deriving Repr, Lean.ToExpr

def Mode.method : Mode → TemporalInvalid.Op
  | .replace => .withPlainTime
  | .combine => .toPlainDateTime
  | .year | .day => .toPlainDate
  | .zone | .nested _ => .toZonedDateTime

def Mode.allowed (f : Family) : Mode → Bool
  | .replace => decide (f = .dateTime ∨ f = .zonedDateTime)
  | .combine | .nested _ => decide (f = .date)
  | .year => decide (f = .monthDay)
  | .day => decide (f = .yearMonth)
  | .zone => decide (f = .dateTime)

def Mode.steps : Mode → Steps
  | .replace | .combine | .nested _ => accesses .time false
  | .year => [(ascii "year",.number)]
  | .day => [(ascii "day",.number)]
  | .zone => [(ascii "disambiguation",.text)]

def outerSteps : Steps := [(ascii "timeZone",.raw),(ascii "plainTime",.raw)]

def Mode.leading : Mode → Events
  | .nested outer => events outer outerSteps
  | _ => []

def direct (mode : Mode) : Bool :=
  match mode with
  | .nested outer =>
    verify outer outerSteps &&
    match results outer outerSteps with
    | [.text tz,.reference 9] => decide (tz = ascii "UTC")
    | _ => false
  | _ => true

def preliminary (m : Mode) :=
  match m with
  | .nested outer => Reads outer outerSteps [.text (ascii "UTC"),.reference 9] m.leading
  | _ => True

private theorem pair {xs : List Scalar}
    (hit : (match xs with
    | [.text tz,.reference 9] => decide (tz = ascii "UTC")
    | _ => false) = true) : xs = [.text (ascii "UTC"),.reference 9] := by
  split at hit
  · rw [of_decide_eq_true hit]
  · cases hit

theorem before {m} (ok : direct m = true) : preliminary m := by
  cases m <;> try trivial
  case nested outer =>
    rw [direct,Bool.and_eq_true] at ok
    have good := TemporalBagEvents.verifiedReads ok.1
    rw [pair ok.2] at good
    exact good

structure Argument (m : Mode) (b : Bag) (log : Events) : Prop where
  outer : preliminary m
  inner : Reads b m.steps (results b m.steps) (events b m.steps)
  combined : ∃ values, TemporalBagEvents.run b m.steps m.leading = some (values,log)

def trace (m : Mode) (b : Bag) (log : Events) :=
  direct m && verify b m.steps && checkLog (m.leading ++ events b m.steps) log

theorem argument {m b log} (ok : trace m b log = true) : Argument m b log := by
  rw [trace,Bool.and_eq_true,Bool.and_eq_true] at ok
  have inner := TemporalBagEvents.verifiedReads ok.1.2
  rw [← log_eq ok.2]
  exact ⟨before ok.1.1,inner,_,inner.actual m.leading⟩

end JsProof.Test262.TemporalComposeEvents
