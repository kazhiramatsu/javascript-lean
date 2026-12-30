import ObjectTemporalMonthReferenceDate
import Test262TemporalMonthBound
import Test262TemporalLunarPair

/-!
Source tables keep an explicit year for ordinal construction.
Month-code construction omits the year and uses the complete reference
window. The two families place their invalid-code callbacks at
different points in the traversal.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalMonthReference
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Civil MonthReference
open TemporalMonthBound (Mode site)
open TemporalLunarPair (Row Overflow)
open TemporalInvalid (Realm Live)
open TemporalLunarDelta (numeric allRead)
open GeneratorMeta (ascii)
open Objects.Intl

abbrev Tokens := TemporalLex.Tokens
abbrev lexAll := TemporalLex.lexAll

structure Layout where
  system : Civil.System
  perRow : Bool
  bad : Code
  ordinary : Code
  excess : Overflow
  deriving Lean.ToExpr

structure Program where
  layout : Layout
  rows : List Row
  deriving Lean.ToExpr

def Layout.invalid (l : Layout) := [(Mode.reject,l.bad),(Mode.implicit,l.ordinary)]

def Layout.name (perRow : Bool) := if perRow then "monthDayCases" else "leapMonthCases"

def Layout.intro (l : Layout) := if l.perRow then [] else l.invalid
def Layout.inside (l : Layout) := if l.perRow then l.invalid else []

def allowed (l : Layout) :=
  TemporalLunarDelta.allowed l.system &&
    l.invalid.all (fun req => TemporalMonthBound.excluded l.system req.2)

def pairArgs (s : Civil.System) (x : Row) (code : Bool) : Enumerate.Fields :=
  (if code then [(ascii "monthCode",.primitive (.text (ascii x.code.text)))]
    else [(ascii "year",numeric x.year),(ascii "month",numeric x.month)]) ++
    [(ascii "day",numeric x.day),(ascii "calendar",.primitive (.text (ascii s.name)))]

def probeArgs (s : Civil.System) (code : Code) : Enumerate.Fields :=
  [(ascii "monthCode",.primitive (.text (ascii code.text))),(ascii "day",numeric 1),
    (ascii "calendar",.primitive (.text (ascii s.name)))]

def outside (s : Civil.System) (x : Row) (n : Nat) : Enumerate.Fields :=
  [(ascii "year",numeric x.year),(ascii "month",numeric n),(ascii "day",numeric 1),
    (ascii "calendar",.primitive (.text (ascii s.name)))]

def host (r : Realm) : TemporalDistance.Host :=
  {TemporalDistance.Example.realm with objectProto := r.objectProto, arrayProto := r.arrayProto}

end JsProof.Test262.TemporalMonthReference
