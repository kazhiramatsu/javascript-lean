import Test262TemporalLunarPairRows

/-!
The two argument object literals select distinct properties of the
iteration value. Each family has its own observation and comparison.
Require the same zone, all six time fields, and the year-month ISO day.
-/

set_option Elab.async false
set_option backward.match.sparseCases false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
set_option exponentiation.threshold 4096
namespace JsProof.Test262.TemporalLunarPair
open Objects Objects.Temporal
open Values (Number Text)
open TemporalConstruct (Input Literal)
open Objects.Temporal.Civil
open TemporalMerge (Params)
open TemporalLunarDelta (payload allowed bag dateFields numeric present allRead readAll)
open TemporalLunarUpdate (midnight)
open TemporalDistance (Host Live)
open GeneratorMeta (ascii)
open Objects.Intl
open TemporalLex (Reader take word arrow family)
open TemporalMerge.Parser (number unsigned monthCode helper)

def variableName (k : CalendarYear.Kind) (byCode : Bool) :=
  (if k == .yearMonth then "ym" else "date") ++ (if byCode then "2" else "")

def label (k : CalendarYear.Kind) (byCode : Bool) :=
  "constructing " ++ k.family.name ++ " from month " ++ if byCode then "code" else "number"

def make (k : CalendarYear.Kind) (byCode : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "const",.word (variableName k byCode),.eq,.word "Temporal",.dot,
    .word k.family.name,.dot,.word "from",.lp,.lc,.word "year",.comma,
    .word (if byCode then "monthCode" else "month"),.comma] t
  let t ← if k == .yearMonth then some t else take [.word "day",.comma] t
  let t ← utc (k == .zoned) t
  take [.word "calendar",.rc,.rp,.semi] t

def assertion (k : CalendarYear.Kind) (byCode : Bool) (t : Tokens) : Option Tokens := do
  let t ← take [.word "TemporalHelpers",.dot,.word (helper k),.lp,.word (variableName k byCode)] t
  let t ← if k == .zoned then take [.dot,.word "toPlainDateTime",.lp,.rp] t else some t
  let t ← take [.comma,.word "year",.comma,.word "month",.comma,.word "monthCode",.comma] t
  let t ← if k == .yearMonth then some t else take [.word "day",.comma] t
  let t ← if k == .zoned || k == .dateTime then
    take [.number 0,.comma,.number 0,.comma,.number 0,.comma,.number 0,.comma,
      .number 0,.comma,.number 0,.comma] t else some t
  let t ← take [.str (ascii (label k byCode))] t
  let t ← if k == .yearMonth then take [.comma,.word "undefined",.comma,
    .word "undefined",.comma,.word "referenceDay"] t else some t
  take [.rp,.semi] t

def equalLabel (k : CalendarYear.Kind) :=
  let name := match k with
    | .date => "date"
    | .dateTime | .zoned => "datetime"
    | .yearMonth => "year-month"
  ascii (name ++ " from month should equal " ++ name ++ " from month code")

def comparison (k : CalendarYear.Kind) (t : Tokens) : Option Tokens := do
  let a := variableName k false
  let b := variableName k true
  let t ← if k == .zoned then take [.word "TemporalHelpers",.dot,.word "assertZonedDateTimesEqual",
      .lp,.word a,.comma,.word b,.comma] t
    else take [.word "assert",.dot,.word "sameValue",.lp,.word a,.dot,.word "equals",.lp,
      .word b,.rp,.comma,.word "true",.comma] t
  take [.str (equalLabel k),.rp,.semi] t

def finish (ts : Tokens) : Option (CalendarYear.Kind × Overflow) := do
  let t ← take [.rb,.semi,.word "for",.lp,.word "var",.lc,.word "year",.comma,
    .word "month",.comma,.word "monthCode",.comma] ts
  let ym := take [.word "referenceDay",.comma] t
  let t ← if let some t := ym then some t else take [.word "day"] t
  let t ← take [.rc,.word "of",.word "leapMonthCases",.rp,.lc] t
  let (_,u) ← word (← take [.word "const"] t)
  let (f,_) ← family (← take [.eq] u)
  let k ← CalendarYear.ofFamily f
  guard (ym.isSome = (k == .yearMonth))
  let t ← assertion k false (← make k false t)
  let t ← assertion k true (← make k true t)
  return (k,← excess f (← comparison k t))

end JsProof.Test262.TemporalLunarPair
