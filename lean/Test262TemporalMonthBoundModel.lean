import ObjectTemporalMonthBoundLimit
import Test262TemporalInfinityLex
import Test262TemporalLunarDeltaReadback

/-!
ParseMonthCode accepts more codes than a particular calendar can
represent. Keep the three literals independent and check the grammar
before using the calendar-specific exclusion.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthBound
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthBound
open TemporalInvalid (Realm Site Live)
open TemporalLunarDelta (numeric allRead)
open Objects.Intl
open GeneratorMeta (ascii key)

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalInfinity.lexAll

def site : Site := ⟨.monthDay,.fromString⟩

inductive Mode where
  | implicit | constrain | reject
  deriving DecidableEq, Lean.ToExpr, Repr

def Mode.word : Mode → String
  | .implicit | .constrain => "constrain"
  | .reject => "reject"

def Mode.options (mode : Mode) : Enumerate.Fields :=
  [(ascii "overflow",.primitive (.text (ascii mode.word)))]

def message (mode : Mode) (c : Code) (calendar : String) : String :=
  c.text ++ match mode with
    | .implicit => " should not be a valid month code for " ++ calendar ++ " calendar"
    | .constrain => " should not be valid for " ++ calendar ++ " calendar even with constrain overflow"
    | .reject => " should not be valid for " ++ calendar ++ " calendar with reject overflow"

structure Program where
  system : Civil.System
  implicitCode : Code
  constrainCode : Code
  rejectCode : Code
  deriving Lean.ToExpr

def Program.requests (p : Program) :=
  [(Mode.implicit,p.implicitCode),(Mode.constrain,p.constrainCode),(Mode.reject,p.rejectCode)]

def fields (s : Civil.System) (c : Code) : Enumerate.Fields :=
  [(ascii "calendar",.primitive (.text (ascii s.name))),
    (ascii "monthCode",.primitive (.text (ascii c.text))),(ascii "day",numeric 1)]

def wellFormed (c : Code) :=
  decide (c.number ≤ 99 ∧ (0 < c.number ∨ c.leap = true))

def excluded (s : Civil.System) (c : Code) :=
  wellFormed c && !MonthBound.fits s c

def check (p : Program) :=
  p.requests.all fun request => excluded p.system request.2

end JsProof.Test262.TemporalMonthBound
