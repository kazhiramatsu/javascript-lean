import Test262TemporalMonthReferenceRows

/-!
The declaration and binding order determine when the bad-code
assertions take place. Check both helper arguments, the direct equality
call and both numerical overflow probes to the end of the loop.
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
open TemporalLex (Reader take string)
open TemporalMerge.Parser (number unsigned monthCode)
open TemporalLunarPair (setup throwing rejecting excess)

def construct (code : Bool) (ts : Tokens) : Option Tokens := do
  let id := if code then "md2" else "md"
  let t ← take [.word "const",.word id,.eq,.word "Temporal",.dot,
    .word "PlainMonthDay",.dot,.word "from",.lp,.lc] ts
  let t ← if code then take [.word "monthCode"] t
    else take [.word "year",.comma,.word "month"] t
  take [.comma,.word "day",.comma,.word "calendar",.rc,.rp,.semi,
    .word "TemporalHelpers",.dot,.word "assertPlainMonthDay",.lp,.word id,.comma,
    .word "monthCode",.comma,.word "day",.comma,.str (ascii id),.comma,
    .word "referenceYear",.rp,.semi] t

def loop (perRow : Bool) (ts : Tokens) : Option Tokens := do
  let t ← take [.word "for",.lp,.word "var",.lc] ts
  let t ← if perRow then take [.word "monthCode",.comma,.word "month",.comma,
      .word "day",.comma,.word "year",.comma] t
    else take [.word "year",.comma,.word "month",.comma,.word "monthCode",.comma,
      .word "day",.comma] t
  let t ← take [.word "referenceYear",.rc,.word "of",.word (Layout.name perRow),.rp,.lc] t
  let t ← construct true (← construct false t)
  take [.word "assert",.dot,.word "sameValue",.lp,.word "md",.dot,.word "equals",
    .lp,.word "md2",.rp,.comma,.word "true",.rp,.semi] t

structure EndTable where
  perRow : Bool
  bad : Code
  ordinary : Code
  overflow : Overflow
  deriving Lean.ToExpr

def finish (ts : Tokens) : Option EndTable := do
  let t ← take [.rb,.semi] ts
  if let some ((a,b),u) := pair t then
    return ⟨false,a,b,← excess .monthDay (← loop false u)⟩
  let ((a,b),u) ← pair (← loop true t)
  return ⟨true,a,b,← excess .monthDay u⟩

def checked (s : Civil.System) (perRow : Bool) (xs : List Row) (e : EndTable) :
    Option Program := do
  guard (perRow = e.perRow)
  return ⟨⟨s,perRow,e.bad,e.ordinary,e.overflow⟩,xs⟩

def parse (ts : Tokens) : Option Program := do
  let ((s,perRow),t) ← beginTable ts
  let (xs,t) ← rows 48 t
  checked s perRow xs (← finish t)

end JsProof.Test262.TemporalMonthReference
